import TetraStereo.Combinatorics.UniversalMolPortOrbit
import TetraStereo.Combinatorics.UniversalMolPortFinite
import TetraStereo.Combinatorics.UniversalMolPortCompression
import TetraStereo.Combinatorics.UniversalMolPortAdd

/-!
# Recovering reversible partial systems from bounded observations

Test at most k shared-start returns at once when k is positive and
the population is less than 2^(k+1). Every test word can have fewer
than twice the squared population letters. When each returning word
acts as a partial identity, one word at a time suffices.

The arity must be positive even for one state: an empty list cannot
tell whether a move is enabled.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A I : Type} (p q : System A I)

theorem run_conjugate (u : Equiv.Perm I)
    (h : ∀ a i, (p.step a i).map u = q.step a (u i)) (w : Word A) (i : I) :
    (run p w i).map u = run q w (u i) := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [run,run,← h]
    cases p.step a i with
    | none => rfl
    | some j => exact ih j

variable [Fintype I] [DecidableEq I]

theorem trace_conjugate (u : Equiv.Perm I)
    (h : ∀ a i, (p.step a i).map u = q.step a (u i)) (ws : List (Word A)) :
    trace p ws = trace q ws := by
  have eq (w : Word A) (i : I) : run q w (u i) = some (u i) ↔ run p w i = some i := by
    rw [← run_conjugate p q u h]
    cases run p w i <;> simp
  apply Finset.card_bijective u u.bijective
  intro i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.all_eq_true,decide_eq_true_eq,eq]

theorem recover (h : ∀ ws, trace p ws = trace q ws) :
    ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  apply conjugate
  intro P
  simpa only [decide_eq_true_eq] using
    Joint.profile_counts (fun w i => decide (run p w i = some i))
      (fun w j => decide (run q w j = some j)) h P

theorem rigid_iff (hp : RigidReturns p) (hq : RigidReturns q) :
    (∀ w : Word A, w.length < 2 * (Fintype.card I)^2 → trace p [w] = trace q [w]) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  constructor
  · intro h
    have check (ws) (n : Joint.Short (Fintype.card I) 1 ws) : trace p ws = trace q ws := by
      cases ws with
      | nil => simp [trace]
      | cons w ws =>
        have z : ws = [] := by simpa using n.1
        subst ws
        exact h w (n.2 w List.mem_cons_self)
    exact recover p q (hp.compare hq (fun w => shorten p q 1 check [w] le_rfl))
  rintro ⟨u,h⟩ w _
  exact trace_conjugate p q u h [w]

private theorem trace_le (xs ys : List (Word A)) (sub : ∀ i, Return p xs i → Return p ys i) :
    trace p xs ≤ trace p ys := by
  apply Finset.card_le_card
  intro i h
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.all_eq_true,decide_eq_true_eq] at h ⊢
  exact sub i h

/-- A compression chosen for the right system only needs to preserve
the original returns on the left. Its extra returners give an inequality. -/
private theorem transfer_le (k : ℕ) (pos : 0 < k) (small : Fintype.card I < 2^(k+1))
    (h : ∀ ws : List (Word A), ws.length ≤ k → trace p ws = trace q ws)
    (xs : List (Word A)) : trace p xs ≤ trace q xs := by
  obtain ⟨ys,len,built,same⟩ := compress q xs k pos small
  exact (trace_le p xs ys (fun _ r w hw => (built w hw).preserve r)).trans
    ((h ys len).le.trans (trace_le q ys xs (fun i => (same i).mp)))

theorem logarithmic_iff (k : ℕ) (pos : 0 < k) (small : Fintype.card I < 2^(k+1)) :
    (∀ ws, Joint.Short (Fintype.card I) k ws → trace p ws = trace q ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  constructor
  · intro h
    have h' := shorten p q k h
    exact recover p q fun xs => le_antisymm (transfer_le p q k pos small h' xs)
      (transfer_le q p k pos small (fun ws n => (h' ws n).symm) xs)
  rintro ⟨u,h⟩ ws _
  exact trace_conjugate p q u h ws

/-- For the given pair of systems a spanning list of actual tests
suffices. This is an existence bound on list size, not a search cost. -/
theorem selected_iff (k : ℕ) (pos : 0 < k) (small : Fintype.card I < 2^(k+1)) :
    ∃ xs : List (List (Word A)), xs.length ≤ 2 * Fintype.card I ∧
      (∀ ws ∈ xs, Joint.Short (Fintype.card I) k ws) ∧
      ((∀ ws ∈ xs, trace p ws = trace q ws) ↔
        ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i)) := by
  obtain ⟨xs,len,short,_,test⟩ := select_tests p q k
  refine ⟨xs,len,short,?_,?_⟩
  · exact fun h => (logarithmic_iff p q k pos small).mp fun ws n => test.mp h ws n.1
  rintro ⟨u,h⟩ ws _
  exact trace_conjugate p q u h ws

private def oneState (enabled : Bool) : System Unit Unit where
  step _ i := if enabled then some i else none
  back := by rintro a ⟨⟩ ⟨⟩; rfl

theorem zero_insufficient :
    ∃ p q : System Unit Unit,
      (∀ ws : List (Word Unit), ws.length ≤ 0 → trace p ws = trace q ws) ∧
      trace p [[((),false)]] = 1 ∧ trace q [[((),false)]] = 0 ∧
      ¬∃ u : Equiv.Perm Unit, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  refine ⟨oneState true,oneState false,?_,by decide +kernel,by decide +kernel,?_⟩
  · intro ws n
    have e : ws = [] := by simpa using n
    simp [e,trace]
  rintro ⟨u,h⟩
  have e := h ((),false) ()
  simp [oneState] at e

assert_kernel_only run_conjugate
assert_kernel_only trace_conjugate
assert_kernel_only recover
assert_kernel_only rigid_iff
assert_kernel_only logarithmic_iff
assert_kernel_only selected_iff
assert_kernel_only zero_insufficient

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

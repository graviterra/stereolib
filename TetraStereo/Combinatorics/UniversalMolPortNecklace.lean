import TetraStereo.Combinatorics.UniversalMolPortPaths
import TetraStereo.Combinatorics.UniversalMolPortReconstruction

/-!
# Return observations as assignment counts on rings of degree at most three

For each nonempty word w beginning with a, connect fresh entry and
exit sites both by w and by a followed by its reverse. Use another
such two-step path from the exit to the next entry, and close the
last connection at the first entry. Each interior is independent.
No equality labels or total transitions are assumed.

The type below retains every intermediate state. Empty test words
are discarded before the construction. An empty list leaves one site.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

namespace Wire
variable {A I : Type} (p : System A I)

def check (a : A × Bool) : Word A := [a,(a.1,!a.2)]

theorem check_iff (a : A × Bool) (i j : I) :
    run p (check a) i = some j ↔ i = j ∧ ∃ z, p.step a i = some z := by
  have e : check a = screen [[a]] := rfl
  rw [e,screen_iff]
  simp [run]

def block (a : A × Bool) (w : Word A) : Cable I :=
  series (parallel (path p (a::w)) (path p (check a))) (path p (check a))

def chain : List (Word A) → Cable I
  | [] => direct some
  | []::ws => chain ws
  | (a::w)::ws => series (block p a w) (chain ws)

def Ring (ws : List (Word A)) := Σ i : I, chain p ws i i

open scoped Classical in
noncomputable def passed (ws : List (Word A)) (i : I) : Option I :=
  if Return p ws i then some i else none

theorem passed_iff (ws : List (Word A)) (i j : I) :
    passed p ws i = some j ↔ i = j ∧ Return p ws i := by
  classical
  by_cases h : Return p ws i <;> simp [passed,h]

private theorem available (a : A × Bool) (w : Word A) (i : I)
    (h : run p (a::w) i = some i) : run p (check a) i = some i := by
  rw [run,Option.bind_eq_some_iff] at h
  obtain ⟨z,e,_⟩ := h
  exact (check_iff p a i i).mpr ⟨rfl,z,e⟩

theorem block_models (a : A × Bool) (w : Word A) :
    Models (block p a w) (passed p [a::w]) := by
  have pair : Models (parallel (path p (a::w)) (path p (check a))) (passed p [a::w]) := by
    apply (path_models p (a::w)).parallel_of (path_models p (check a))
    intro i j
    rw [passed_iff]
    simp only [Return,List.forall_mem_singleton]
    constructor
    · rintro ⟨h,e⟩
      obtain ⟨rfl,_⟩ := (check_iff ..).mp e
      exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨h,available p a w i h⟩
  apply pair.series_of (path_models p (check a))
  intro i j
  simp only [passed_iff,Return,List.forall_mem_singleton]
  constructor
  · rintro ⟨k,⟨rfl,h⟩,e⟩
    exact ⟨((check_iff ..).mp e).1,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨i,⟨rfl,h⟩,available p a w i h⟩

private theorem returns_cons (w : Word A) (ws : List (Word A)) (i : I) :
    Return p (w::ws) i ↔ run p w i = some i ∧ Return p ws i :=
  List.forall_mem_cons

theorem chain_models (ws : List (Word A)) : Models (chain p ws) (passed p ws) := by
  induction ws with
  | nil =>
    have h : passed p [] = some := by funext i; simp [passed,Return]
    rw [h]
    exact direct_models some
  | cons u ws ih =>
    cases u with
    | nil =>
      have h : passed p ([]::ws) = passed p ws := by
        funext i
        by_cases ok : Return p ws i
        · have h' := (returns_cons p [] ws i).mpr ⟨rfl,ok⟩
          unfold passed
          rw [if_pos h',if_pos ok]
        · have h' : ¬ Return p ([]::ws) i := fun u => ok ((returns_cons ..).mp u).2
          unfold passed
          rw [if_neg h',if_neg ok]
      rw [h]
      exact ih
    | cons a w =>
      apply (block_models p a w).series_of ih
      intro i j
      have single : Return p [a::w] i ↔ run p (a::w) i = some i :=
        List.forall_mem_singleton
      simp only [passed_iff,single,returns_cons]
      constructor
      · rintro ⟨k,⟨rfl,h⟩,e,t⟩
        exact ⟨e,h,t⟩
      · rintro ⟨e,h,t⟩
        exact ⟨i,⟨rfl,h⟩,e,t⟩


noncomputable def ringEquiv (ws : List (Word A)) :
    Ring p ws ≃ {i : I // Return p ws i} := by
  let f : Ring p ws → {i : I // Return p ws i} :=
    fun z => ⟨z.1,((passed_iff p ws _ _).mp
      (((chain_models p ws).exactAt _ _).mp ⟨z.2⟩)).2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    have eq : i = j := congrArg Subtype.val e
    subst j
    rw [((chain_models p ws).unique i i).elim x y]
  · rintro ⟨i,h⟩
    obtain ⟨z⟩ := ((chain_models p ws).exactAt i i).mpr ((passed_iff ..).mpr ⟨rfl,h⟩)
    exact ⟨⟨i,z⟩,rfl⟩

def edges : List (Word A) → ℕ
  | [] => 0
  | []::ws => edges ws
  | (a::w)::ws => (a::w).length + 2*(check a).length + edges ws

theorem edge_budget (ws : List (Word A)) :
    edges ws ≤ (ws.map List.length).sum + 4*ws.length := by
  induction ws with
  | nil => simp [edges]
  | cons w ws ih =>
    cases w <;> simp [edges,check] <;> omega

variable [Fintype I] [DecidableEq I]

theorem ring_count (ws : List (Word A)) : Nat.card (Ring p ws) = trace p ws := by
  classical
  rw [Nat.card_congr (ringEquiv p ws),Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold trace Joint.hits
  congr 1
  ext i
  simp [Return,List.all_eq_true]

theorem ring_iff (q : System A I) (k : ℕ) (pos : 0 < k)
    (bound : Fintype.card I < 2^(k+1) ∨ Determines I k) :
    (∀ ws, Joint.Short (Fintype.card I) k ws →
      Nat.card (Ring p ws) = Nat.card (Ring q ws)) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  simp only [ring_count]
  exact reconstruction_iff p q k pos bound

assert_kernel_only block_models
assert_kernel_only chain_models
assert_kernel_only ringEquiv
assert_kernel_only edge_budget
assert_kernel_only ring_count
assert_kernel_only ring_iff
end Wire
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port


import TetraStereo.Combinatorics.UniversalMolPortRecovery
import TetraStereo.Combinatorics.UniversalMolMirrorJointSharp

/-!
# Two simultaneous tests are necessary and sufficient on seven states

The lower bound already holds for the everywhere-defined members of
the partial class. Embed the Fano point and line actions, retaining
their individual return counts and their two-word discrepancy.
The upper bound also allows arbitrary missing transitions.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
variable {A I : Type}

def total (f : A → Equiv.Perm I) : System A I where
  step a i := some (Joint.step f a i)
  back := by
    rintro ⟨a,_|_⟩ i j <;> simp [Joint.step,Equiv.symm_apply_eq] <;> exact eq_comm

theorem run_total (f : A → Equiv.Perm I) (w : Word A) (i : I) :
    run (total f) w i = some (Joint.run f w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => exact ih (Joint.step f a i)

theorem trace_total [Fintype I] [DecidableEq I] (f : A → Equiv.Perm I) (ws : List (Word A)) :
    trace (total f) ws = Joint.trace f ws := by
  unfold trace Joint.trace Joint.hits
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,List.all_eq_true,decide_eq_true_eq,run_total,Option.some.injEq]

theorem fano :
    ∃ p q : System Seven.Gate Seven.Sheet,
      (∀ ws : List Seven.Word, ws.length ≤ 1 → trace p ws = trace q ws) ∧
      trace p [Seven.first,Seven.second] = 1 ∧ trace q [Seven.first,Seven.second] = 0 ∧
      ¬∃ u : Equiv.Perm Seven.Sheet, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  let p := total (Seven.route false)
  let q := total (Seven.route true)
  have left : trace p [Seven.first,Seven.second] = 1 :=
    (trace_total ..).trans Seven.pair_reading.1
  have right : trace q [Seven.first,Seven.second] = 0 :=
    (trace_total ..).trans Seven.pair_reading.2
  refine ⟨p,q,fun ws n => ?_,left,right,?_⟩
  · exact (trace_total ..).trans ((Seven.alone ws n).trans (trace_total ..).symm)
  rintro ⟨u,h⟩
  exact Nat.one_ne_zero (left.symm.trans ((trace_conjugate p q u h _).trans right))

def Sufficient (k : ℕ) := ∀ (A : Type) (p q : System A Seven.Sheet),
  (∀ ws : List (Word A), ws.length ≤ k → trace p ws = trace q ws) →
    ∃ u : Equiv.Perm Seven.Sheet, ∀ a i, (p.step a i).map u = q.step a (u i)

theorem sharp (k : ℕ) : Sufficient k ↔ 2 ≤ k := by
  constructor
  · intro test
    by_contra lo
    obtain ⟨p,q,one,_,_,no⟩ := fano
    exact no (test _ p q (fun ws n => one ws (by omega)))
  intro lo A p q all
  apply (logarithmic_iff p q 2 (by decide) (by decide +kernel)).mp
  exact fun ws n => all ws (n.1.trans lo)

theorem sharp_short (k : ℕ) :
    (∀ (A : Type) (p q : System A Seven.Sheet),
      (∀ ws, Joint.Short 7 k ws → trace p ws = trace q ws) →
        ∃ u : Equiv.Perm Seven.Sheet, ∀ a i, (p.step a i).map u = q.step a (u i)) ↔
      2 ≤ k := by
  rw [← sharp]
  constructor
  · exact fun test A p q h => test A p q (fun ws b => h ws b.1)
  intro test A p q h
  apply test A p q
  exact shorten p q k (by simpa only [Seven.Sheet,Fintype.card_fin] using h)

assert_kernel_only total
assert_kernel_only run_total
assert_kernel_only trace_total
assert_kernel_only fano
assert_kernel_only sharp
assert_kernel_only sharp_short

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

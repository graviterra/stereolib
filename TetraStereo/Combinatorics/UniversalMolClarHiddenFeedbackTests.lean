import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackGapped
import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteHierarchy

/-! # Fresh-copy tests with unbounded rounds of within-copy Pauli feedback -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {r : Bool}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

/-- Each copy may be explored in any order with a fresh adaptive
single-spin policy. Both the policy and the decision to continue
may depend on all preceding measurements and classical randomness. -/
inductive PauliTest (r : Bool) (v w : Bits I → ℂ) : ℕ → Result → Result → Prop
  | stop (k : ℕ) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
      PauliTest r v w k ⟨p,0⟩ ⟨p,0⟩
  | random {k : ℕ} {K : Type} [Fintype K] (P : K → ℝ) (p : Distribution P)
      {A B : K → Result} (next : ∀ z, PauliTest r v w k (A z) (B z)) :
      PauliTest r v w k (mix P A 0) (mix P B 0)
  | rows {k j : ℕ} {Z : Type} [Fintype Z] (L : (Sites I → Z) → Sites I → Z → Bra)
      (h : Route.Policy j (PauliRows r) L)
      {A B : (Sites I → Z) → Result} (next : ∀ z, PauliTest r v w k (A z) (B z)) :
      PauliTest r v w (k+1) (mix (pathTable L v) A 1) (mix (pathTable L w) B 1)

theorem PauliTest.reverse (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1) (t : PauliTest r v w k x y) :
    PauliTest r w v k y.flip x.flip := by
  induction t with
  | stop k p lo hi => exact .stop k (1-p) (sub_nonneg.mpr hi) (sub_le_self _ lo)
  | random P p _ ih =>
    rw [flip_mix p,flip_mix p]
    exact .random P p ih
  | rows L h _ ih =>
    rw [flip_mix (path_dist h (fun _ a => a.1) hw),flip_mix (path_dist h (fun _ a => a.1) hv)]
    exact .rows L h ih

def PauliLoss (r : Bool) (n : ℕ) (v w : Bits I → ℂ) :=
  ∀ {j : ℕ} {Z : Type} [Fintype Z] (L : (Sites I → Z) → Sites I → Z → Bra),
    Route.Policy j (PauliRows r) L → rootLoss (pathTable L v) (pathTable L w) ≤ 2 * branchMass r n

theorem PauliTest.one (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1)
    (bound : PauliLoss r n v w) (t : PauliTest r v w k x y) :
    OneBudget (branchMass r n) k x y := by
  induction t with
  | stop k p lo hi => exact one_stop _ k p lo hi
  | random P p _ ih => exact one_step (c := 0) p p (by simp) ih
  | rows L h _ ih =>
    exact one_step (path_dist h (fun _ a => a.1) hv) (path_dist h (fun _ a => a.1) hw)
      (by simpa using bound L h) ih

assert_kernel_only PauliTest.reverse
assert_kernel_only PauliTest.one

end
end TetraStereo.Clar.Hidden

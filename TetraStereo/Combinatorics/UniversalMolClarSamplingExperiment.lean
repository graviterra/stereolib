import TetraStereo.Combinatorics.UniversalMolClarSamplingRisk

/-! # One set of scores estimates every bounded transition observable at once -/
namespace TetraStereo.Clar.Sampling
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Quantum Product Inertia
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {n r : ℕ}
  {A : Ens (Bits I) r} {W : Pair E → Bits I → ℂ} {O : Obs (Bits I)} {ε : ℝ}

def target (V : Ens (Drawing E) r) (d : Pair E) := gram V d.1 d.2
def bounded (E : I → I → Prop) (O : Obs (Bits I)) :=
  ∀ d : Pair E, ‖pull (code E) O d.1 d.2‖ ≤ 1

structure Unbiased (c : Chart E) (W : Pair E → Bits I → ℂ) : Prop where
  limit : ∀ d z, ‖W d z‖ ≤ XYZ.ceiling c
  correct : ∀ {r : ℕ} (V : Ens (Drawing E) r) d,
    mean (XYZ.frequency c (encode (code E) V)) (W d) = target V d

theorem exists_weights (c : Chart E) : ∃ W, Unbiased c W := by
  have e (d : Pair E) := XYZ.decoder c d.swap
  choose W b k using e
  refine ⟨W,fun d z => (b d z).trans ?_,fun V d => k d V⟩
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (pow_le_pow_right₀ (by norm_num) (XYZ.distance_bound _ _ _))) (by positivity)

def predict (W : Pair E → Bits I → ℂ) (y : Fin n → Bits I) (O : Obs (Bits I)) :=
  ∑ d, estimate (W d) y * pull (code E) O d.1 d.2

theorem predict_error (V : Ens (Drawing E) r) (o : bounded E O) (W : Pair E → Bits I → ℂ)
    (y : Fin n → Bits I) :
    ‖predict W y O - Quantum.read (encode (code E) V) O‖ ≤ loss W (target V) y := by
  have h : Quantum.read (encode (code E) V) O =
      ∑ d, target V d * pull (code E) O d.1 d.2 := by
    rw [compress,Fintype.sum_prod_type]
    rfl
  rw [h,predict,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun d _ => by
    rw [←sub_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (o d)

def fails (A : Ens (Bits I) r) (W : Pair E → Bits I → ℂ) (ε : ℝ) (y : Fin n → Bits I) :=
  ∃ O, bounded E O ∧ ε ≤ ‖predict W y O - Quantum.read A O‖

assert_kernel_only exists_weights
assert_kernel_only predict_error
end
end TetraStereo.Clar.Sampling

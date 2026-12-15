import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Stability of a nearly orthonormal three-vector frame

The coefficient estimates hold in any real inner product space.
Dimension enters only when an injective linear map is used to span
the ambient space.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Dimension

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def UnitSq (ε : ℝ) (a : V) := |‖a‖^2 - 1| ≤ ε
def SmallDot (ε : ℝ) (a b : V) := |⟪a,b⟫_ℝ| ≤ 3/2 * ε

structure Frame (ε : ℝ) (z a b : V) : Prop where
  uz : UnitSq ε z
  ua : UnitSq ε a
  ub : UnitSq ε b
  za : SmallDot ε z a
  zb : SmallDot ε z b
  ab : SmallDot ε a b

noncomputable def synth (z a b : V) : (Fin 3 → ℝ) →ₗ[ℝ] V where
  toFun t := t 0 • z + t 1 • a + t 2 • b
  map_add' t u := by simp only [Pi.add_apply]; module
  map_smul' c t := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; module

noncomputable def mass (t : Fin 3 → ℝ) := |t 0| + |t 1| + |t 2|

variable {ε : ℝ} {z a b c d : V}

theorem SmallDot.flip (h : SmallDot ε a b) : SmallDot ε b a := by
  rwa [SmallDot,real_inner_comm]

omit [InnerProductSpace ℝ V] in
theorem UnitSq.nonneg (h : UnitSq ε a) : 0 ≤ ε := (abs_nonneg _).trans h

theorem UnitSq.diag (h : UnitSq ε a) : |1 - ⟪a,a⟫_ℝ| ≤ 3/2 * ε := by
  rw [real_inner_self_eq_norm_sq,abs_sub_comm]
  exact le_trans h (by linarith only [h.nonneg])

theorem UnitSq.dot (h : UnitSq ε a) (k : UnitSq ε b) : |⟪a,b⟫_ℝ| ≤ 1 + ε := by
  apply (abs_real_inner_le_norm a b).trans
  linarith only [(abs_le.mp h).2,(abs_le.mp k).2,sq_nonneg (‖a‖-‖b‖)]

private theorem row (x y z p q r : ℝ) (hp : |1-p| ≤ 3/2 * ε)
    (hq : |q| ≤ 3/2 * ε) (hr : |r| ≤ 3/2 * ε) :
    |x| ≤ |x*p + y*q + z*r| + 3/2 * ε * (|x|+|y|+|z|) := by
  have a : |x - (x*p+y*q+z*r)| ≤ 3/2 * ε * (|x|+|y|+|z|) := by
    rw [show x - (x*p+y*q+z*r) = x*(1-p)-y*q-z*r by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul z]
    have u := abs_sub (x*(1-p)) (y*q)
    rw [abs_mul,abs_mul] at u
    linarith only [u,mul_le_mul_of_nonneg_left hp (abs_nonneg x),
      mul_le_mul_of_nonneg_left hq (abs_nonneg y),mul_le_mul_of_nonneg_left hr (abs_nonneg z)]
  have h := abs_sub_le x (x*p+y*q+z*r) 0
  rw [sub_zero,sub_zero] at h
  linarith only [h,a]

theorem Frame.rows (h : Frame ε z a b) (t : Fin 3 → ℝ) :
    |t 0| ≤ |⟪synth z a b t,z⟫_ℝ| + 3/2 * ε * mass t ∧
    |t 1| ≤ |⟪synth z a b t,a⟫_ℝ| + 3/2 * ε * mass t ∧
    |t 2| ≤ |⟪synth z a b t,b⟫_ℝ| + 3/2 * ε * mass t := by
  simp only [synth,LinearMap.coe_mk,AddHom.coe_mk,inner_add_left,real_inner_smul_left,mass]
  refine ⟨row _ _ _ _ _ _ h.uz.diag h.za.flip h.zb.flip,?_,?_⟩
  · rw [add_comm (t 0 * _),add_comm |t 0|]
    exact row _ _ _ _ _ _ h.ua.diag h.za h.ab.flip
  rw [add_comm _ (t 2 * _),← add_assoc,add_comm _ |t 2|,← add_assoc]
  exact row _ _ _ _ _ _ h.ub.diag h.zb h.ab

theorem Frame.estimate (h : Frame ε z a b) (t : Fin 3 → ℝ) :
    (1 - 9/2 * ε) * mass t ≤ |⟪synth z a b t,z⟫_ℝ| +
      |⟪synth z a b t,a⟫_ℝ| + |⟪synth z a b t,b⟫_ℝ| := by
  have e := h.rows t
  unfold mass at e ⊢
  linarith only [e.1,e.2.1,e.2.2]

theorem Frame.injective (h : Frame ε z a b) (small : ε ≤ 1/10) :
    Function.Injective (synth z a b) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro t ht
  have e := h.estimate t
  simp only [ht,inner_zero_left,abs_zero,add_zero] at e
  have hm : mass t ≤ 0 := nonpos_of_mul_nonpos_right e (by linarith only [small])
  unfold mass at hm
  funext i
  rw [Pi.zero_apply,← abs_eq_zero]
  fin_cases i <;> linarith! only [hm,abs_nonneg (t 0),abs_nonneg (t 1),abs_nonneg (t 2)]

theorem Frame.spans [FiniteDimensional ℝ V] (dim : Module.finrank ℝ V = 3)
    (h : Frame ε z a b) (small : ε ≤ 1/10) :
    Function.Surjective (synth z a b) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [dim])).mp
    (h.injective small)

assert_kernel_only Frame.rows
assert_kernel_only Frame.estimate
assert_kernel_only Frame.injective
assert_kernel_only Frame.spans

end TetraStereo.Combinatorics.Universal.Choice.Dimension

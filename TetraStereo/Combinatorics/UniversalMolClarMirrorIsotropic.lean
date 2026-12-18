import TetraStereo.Combinatorics.UniversalMolClarMirrorTwin
import TetraStereo.Combinatorics.UniversalMolClarOrthogonal

/-! # An orthogonal conjugate exists on every complex two-plane -/
namespace TetraStereo.Clar.Mirror
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {H : Type*} [Fintype H] {U : Obs H}

def bilinear (k f g : H → ℂ) := ∑ i, conj (k i) * (f i * g i)

theorem Unitary.pairing (u : Unitary U) (f g : H → ℂ) :
    form (lift U f) (lift U g) eye = form f g eye := by
  have k := u.orthogonal.2
  have e (i j : H) : (∑ x, conj (U i x) * U j x) = eye i j := by
    simpa only [pull,form_eye,scaled,one_mul] using congrFun (congrFun k i) j
  rw [form_eye,show form f g eye = ∑ i, ∑ j, conj (f i) * g j * eye i j from rfl]
  conv_rhs => simp only [←e,mul_sum]
  simp only [lift,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x _
  ring

theorem Unitary.polar (u : Unitary U) (k f : H → ℂ) :
    form (twin U k f) f eye = bilinear k (lift U f) (lift U f) := by
  rw [←u.pairing,u.first,form_eye]
  simp [reflect,bilinear,mul_assoc]

theorem root (k f g : H → ℂ) (h : bilinear k g g ≠ 0) :
    ∃ t : ℂ, bilinear k (f + t • g) (f + t • g) = 0 := by
  let a := bilinear k f f
  let b := bilinear k f g
  let c := bilinear k g g
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-a*c) (n := 2) (by decide)
  let t := (r-b)/c
  have nc : c ≠ 0 := h
  have z : a + 2*t*b + t^2*c = 0 := by
    dsimp only [t]
    field_simp
    linear_combination hr
  refine ⟨t,?_⟩
  rw [←z]
  simp only [a,b,c,bilinear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype H] in
theorem lift_line {L : Type*} [Fintype L] (V : Code L H) (f g : L → ℂ) (t : ℂ) :
    lift V (f + t • g) = lift V f + t • lift V g := by
  funext i
  simp [lift,add_mul,mul_sum,mul_assoc,sum_add_distrib]

theorem line (u : Unitary U) (k f g : H → ℂ) :
    form (twin U k g) g eye = 0 ∨
      ∃ t : ℂ, form (twin U k (f + t • g)) (f + t • g) eye = 0 := by
  simp only [u.polar,lift_line]
  exact or_iff_not_imp_left.mpr (root _ _ _)

assert_kernel_only Unitary.polar
assert_kernel_only line
end
end TetraStereo.Clar.Mirror

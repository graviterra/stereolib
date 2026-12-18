import TetraStereo.Combinatorics.UniversalMolClarXYZIndependent

/-! # All nonzero entries of a fixed matching column have the same modulus -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {i j v b : I} {d : Pair E} {y z : Bits I}

theorem mod_sq : ∀ p q x y a b, bond p q x y ≠ 0 → bond p q a b ≠ 0 →
    gm (gs (bond p q x y)) (bond p q x y) = gm (gs (bond p q a b)) (bond p q a b) := by
  decide +kernel

theorem same_norm {h k : ℂ} (e : conj h * h = conj k * k) : ‖h‖ = ‖k‖ := by
  rw [←Complex.normSq_eq_conj_mul_self,←Complex.normSq_eq_conj_mul_self] at e
  simpa only [Complex.sq_norm,Real.sqrt_sq (norm_nonneg _)] using
    congrArg Real.sqrt (Complex.ofReal_injective e)

theorem edge_mod (a : edge c y i j ≠ 0) (d : edge c z i j ≠ 0) :
    ‖edge c y i j‖ = ‖edge c z i j‖ := by
  apply same_norm
  unfold edge at *
  rw [←adj,←adj,←mul,←mul]
  apply congrArg embed
  exact mod_sq _ _ _ _ _ _ (fun e => a (by rw [e,zero])) (fun e => d (by rw [e,zero]))

variable [Fintype I]

theorem response_mod {P : Drawing E} (h : response c y P ≠ 0) (g : response c z P ≠ 0) :
    ‖response c y P‖ = ‖response c z P‖ := by
  simp only [response,Oblique.pattern,norm_prod] at *
  exact prod_congr rfl fun i hi => edge_mod (prod_ne_zero_iff.mp h i hi) (prod_ne_zero_iff.mp g i hi)

theorem ordered_mod (h : ordered (edge c y) d ≠ 0) (g : ordered (edge c z) d ≠ 0) :
    ‖ordered (edge c y) d‖ = ‖ordered (edge c z) d‖ := by
  simp [value] at h g
  rw [value,value,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,
    response_mod h.1 g.1,response_mod h.2 g.2]

theorem Scales.norm_eq {p : Pair E → Prop} {m : ℂ} (h : Scales c S p y z m)
    (n : m ≠ 0) (A : Pair E → ℂ) : ‖contribution c S A p y‖ = ‖contribution c S A p z‖ := by
  rw [h.eq A,norm_mul]
  by_cases ne : ∃ d ∈ S, p d ∧ ordered (edge c z) d ≠ 0
  · obtain ⟨d,hd,pd,k⟩ := ne
    have u := h d hd pd
    have e := ordered_mod (u.symm ▸ mul_ne_zero n k : ordered (edge c y) d ≠ 0) k
    rw [u,norm_mul] at e
    have t := mul_right_cancel₀ (norm_ne_zero_iff.mpr k) (e.trans (one_mul _).symm)
    rw [t,one_mul]
  push Not at ne
  have e : contribution c S A p z = 0 := by
    apply sum_eq_zero
    intro d hd
    obtain ⟨x,l⟩ := mem_filter.mp hd
    rw [ne _ x l,mul_zero]
  rw [e,norm_zero,mul_zero]

assert_kernel_only ordered_mod
assert_kernel_only Scales.norm_eq
end
end TetraStereo.Clar.XYZ

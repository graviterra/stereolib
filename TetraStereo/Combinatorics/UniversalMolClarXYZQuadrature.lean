import TetraStereo.Combinatorics.UniversalMolClarXYZAxisPhase

/-! # Real and imaginary interference occur on disjoint sets of outcomes -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Product
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}

def interference (c : Chart E) (P Q : Drawing E) (z : Bits I) :=
  conj (dot (setting c z) (code E P)) * dot (setting c z) (code E Q)

theorem scale_link (c : Chart E) (P Q : Drawing E) (z : Bits I) :
    interference c P Q z =
      (conj (prefactor c) * prefactor c) * ordered (edge c z) (Q,P) := by
  rw [interference,code,code,bond_outcome,bond_outcome,map_mul,value]
  change _ = _ * (response c z Q * conj (response c z P))
  unfold response
  ring

theorem sign_link (c : Chart E) (P : Drawing E) (z : Bits I) :
    (conj (response c z P))^2 = ((∏ i, signR c i) * ∏ i, signL c i) * (response c z P)^2 := by
  rw [response,Oblique.pattern,map_prod,←prod_pow,←prod_pow]
  simp_rw [fun i => edge_sq c (P.property i) z]
  rw [prod_mul_distrib,prod_mul_distrib,Equiv.prod_comp P.val]

theorem phase_link (c : Chart E) (P Q : Drawing E) (z : Bits I) :
    conj (interference c P Q z) = interference c P Q z ∨
      conj (interference c P Q z) = -interference c P Q z := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  simp only [scale_link,value,map_mul,starRingEnd_self_apply,mul_pow,sign_link]
  ring

theorem disjoint (c : Chart E) (P Q : Drawing E) (z : Bits I) :
    (interference c P Q z).re = 0 ∨ (interference c P Q z).im = 0 := by
  rcases phase_link c P Q z with r|r
  · have k := congrArg Complex.im r
    rw [Complex.conj_im] at k
    exact .inr (by linarith)
  have k := congrArg Complex.re r
  rw [Complex.conj_re,Complex.neg_re] at k
  exact .inl (by linarith)

theorem quad (c : Chart E) (P Q : Drawing E) (z : Bits I) :
    |(interference c P Q z).re| + |(interference c P Q z).im| = size c P z * size c Q z := by
  have m : ‖interference c P Q z‖ = size c P z * size c Q z := by
    rw [interference,norm_mul,Complex.norm_conj]; rfl
  rw [←m,Complex.norm_def,Complex.normSq_apply]
  rcases disjoint c P Q z with h|h <;> simp [h,←sq,Real.sqrt_sq_eq_abs]

assert_kernel_only phase_link
assert_kernel_only disjoint
assert_kernel_only quad
end
end TetraStereo.Clar.XYZ

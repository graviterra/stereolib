import TetraStereo.Combinatorics.UniversalMolClarRowRank

/-! # Exact minimum number of extra observations -/
namespace TetraStereo.Clar.Packed
open Finset Columns MvPolynomial Stripe Module
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {n m : ℕ}
  {z : ℕ → Bits I} {y : Fin m → Sites I → ℂ} {f g : Poly (Sites I)}

def MixedRows (z : ℕ → Bits I) (y : Fin m → Sites I → ℂ) (k : Menu n m) :=
  sample (point z y k)

theorem equations (hf : PhysicalData E f) (hg : PhysicalData E g) :
    ∃ a : Double E → ℂ, (∀ x, eval x f - eval x g = ∑ d, a d * eval x (column d)) ∧
      ∑ d, a d * traceZ (column d) = 0 := by
  obtain ⟨u,p⟩ := Columns.coefficients hf.generated
  obtain ⟨v,q⟩ := Columns.coefficients hg.generated
  have r (x) : eval x f - eval x g = ∑ d, (u-v) d * eval x (column d) := by
    rw [p,q]
    simp only [map_sum,map_mul,eval_C,Pi.sub_apply,sub_mul,sum_sub_distrib]
  refine ⟨u-v,r,?_⟩
  simp only [traceZ,mul_sum]
  rw [sum_comm]
  simp only [←r,sum_sub_distrib]
  exact sub_eq_zero.mpr (hf.trace.trans hg.trace.symm)

theorem Census.short (c : Census E z n y) (hf : PhysicalData E f) (hg : PhysicalData E g)
    (obs : ∀ j : Fin n, sample (pt (z j.val)) f = sample (pt (z j.val)) g) :
    ∀ u, sample (pt u) f = sample (pt u) g := by
  obtain ⟨a,h,mass⟩ := equations hf hg
  have k (j : Option (Fin n)) : ∑ d, a d * base E z j d = 0 := by
    cases j with
    | none => exact mass
    | some j =>
      have t := (hf.re _ (point_grid _)).symm.trans
        ((congrArg Complex.ofReal (obs j)).trans (hg.re _ (point_grid _)))
      have r := (h _).symm.trans (sub_eq_zero.mpr t)
      simpa only [base,Option.elim_some,corner] using r
  intro u
  obtain ⟨b,e⟩ := c.row u
  apply congrArg Complex.re
  rw [← sub_eq_zero,h]
  simp only [corner]
  change ∑ d, a d * ZRow E u d = 0
  rw [←e]
  simp only [rowMap,LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  simp only [mul_left_comm (a _) (b _),← mul_sum,k,mul_zero]

theorem Census.complete (c : Census E z n y) (ch : Chart E) (gr : ∀ k i, y k i ∈ grid) :
    Complete E (MixedRows (n := n) z y) := by
  intro f g hf hg obs
  obtain ⟨a,h,mass⟩ := equations hf hg
  have r : ∀ d, a d = 0 := by
    apply (c.x_rows.free c.z_rows).solve c.le
    rintro (_|k)
    · exact mass
    have hgrid : ∀ j, point z y k j ∈ grid := by
      cases k
      · exact point_grid _
      exact gr _
    have t := (hf.re _ hgrid).symm.trans
      ((congrArg Complex.ofReal (obs k)).trans (hg.re _ hgrid))
    exact (h _).symm.trans (sub_eq_zero.mpr t)
  apply Stripe.recover ch hf.generated hg.generated
  intro t
  have u := h (probe ch t)
  simp only [r,zero_mul,sum_const_zero,sub_eq_zero] at u
  exact u

theorem Census.required {T : Type*} [Fintype T] (c : Census E z n y)
    (ch : Chart E) {L : T → Poly (Sites I) →ₗ[ℝ] ℝ}
    (k : ∀ f g, PhysicalData E f → PhysicalData E g →
      (∀ u, sample (pt u) f = sample (pt u) g) → (∀ j, L j f = L j g) → f = g) :
    m ≤ Fintype.card T := by
  let R : Fin n ⊕ T → Poly (Sites I) →ₗ[ℝ] ℝ :=
    Sum.elim (fun j => sample (pt (z j.val))) L
  have ok : Complete E R :=
    fun f g p q h => k _ _ p q (c.short p q (fun j => h (.inl j))) (fun j => h (.inr j))
  have a := ok.lower ch
  rw [←Nat.card_eq_fintype_card (α := Double E),c.size,Fintype.card_sum,Fintype.card_fin] at a
  omega

assert_kernel_only Census.short
assert_kernel_only Census.complete
assert_kernel_only Census.required
end
end TetraStereo.Clar.Packed

import TetraStereo.Combinatorics.UniversalMolClarSupportMoments
import TetraStereo.Combinatorics.UniversalMolClarSupportStability

/-! # A quantitative two-setting witness with no singlet promise

First project an arbitrary ensemble onto the simultaneous zero-spin
constraints. Its squared error is at most the measured spin cost.
Then apply the support bound on that projection. The two reconstruction
errors are orthogonal column by column.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {r m : ℕ}

section
variable {H : Type*} [Fintype H]

theorem squared_triangle (p q : H → ℝ) :
    ∑ x, (p x + q x)^2 ≤
      (Real.sqrt (∑ x, p x ^ 2) + Real.sqrt (∑ x, q x ^ 2))^2 := by
  have a : 0 ≤ ∑ x, p x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have b : 0 ≤ ∑ x, q x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have k := Real.sum_mul_le_sqrt_mul_sqrt univ p q
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum,Real.sq_sqrt a,Real.sq_sqrt b]
  linarith

theorem leak_triangle (P : H → Prop) (A B : Ens H r) :
    leak P B ≤ (Real.sqrt (leak P A) + Real.sqrt (energy (A-B)))^2 := by
  let p := fun x : H × Fin r => if P x.1 then (0 : ℝ) else ‖A x.1 x.2‖
  let q := fun x : H × Fin r => ‖(A-B) x.1 x.2‖
  have a : ∑ x, p x^2 = leak P A := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => by by_cases e : P x <;> simp [p,e,Complex.sq_norm]
  have b : ∑ x, q x^2 = energy (A-B) := by
    simp [q,Fintype.sum_prod_type,Complex.sq_norm,energy]
  rw [← a,← b]
  apply le_trans _ (squared_triangle p q)
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro x _
  by_cases e : P x
  · rw [if_pos e]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [if_neg e]
  apply sum_le_sum
  intro j _
  rw [← Complex.sq_norm]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have t := norm_sub_le (A x j) (A x j - B x j)
  rw [sub_sub_cancel] at t
  simpa [p,q,e] using t

end

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → V → Prop}

theorem orthogonal_energy (A B D : Ens (Spin V) r)
    (o : ∀ j, pairing (ket A j - ket B j) (ket B j - ket D j) = 0) :
    energy (A-D) = energy (A-B) + energy (B-D) := by
  have eq (j : Fin r) : ket (A-D) j = (ket A j - ket B j) + (ket B j - ket D j) := by
    change ket A j - ket D j = _
    abel
  rw [mass_columns,mass_columns,mass_columns,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [eq,mass_orthogonal (o j)];rfl

theorem spin_projection (card : Fintype.card V = 2*m) (A : Ens (Spin V) r) :
    ∃ B, (∀ j, Regular univ (ket B j)) ∧ energy (A-B) ≤ spinCost A ∧
      ∀ D, InSpan E D → energy (A-D) = energy (A-B) + energy (B-D) := by
  choose g h t e using fun j => spin_gap card (ket A j)
  refine ⟨assemble g,h,?_,?_⟩
  · rw [mass_columns,cost_columns]
    exact sum_le_sum fun j _ => t j
  intro D p
  exact orthogonal_energy _ _ _ (fun j =>
    e j _ ((h j).sub (member_invariant (p j)).regular))

theorem two_setting_approx (d : TwoDegenerate E) (card : Fintype.card V = 2*m)
    (A : Ens (Spin V) r) :
    ∃ D, InSpan E D ∧ energy (A-D) ≤ spinCost A + coefficient m *
      (Real.sqrt (leak (Admissible E univ) A) + Real.sqrt (spinCost A))^2 := by
  obtain ⟨B,h,t,e⟩ := spin_projection (E := E) card A
  obtain ⟨D,p,v⟩ := regular_approx d h card.le
  refine ⟨D,p,?_⟩
  rw [e D p]
  apply add_le_add t
  apply le_trans v
  apply mul_le_mul_of_nonneg_left _ (coefficient_nonneg _)
  apply le_trans (leak_triangle (Admissible E univ) A B)
  exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (add_le_add le_rfl (Real.sqrt_le_sqrt t)) _

theorem chart_two_setting {I : Type*} [Fintype I] [DecidableEq I] {G : I → I → Prop}
    (c : Chart G) (A : Ens (Bits I) r) :
    ∃ D, Drawn G D ∧ energy (A-D) ≤ spinCost A + coefficient (Fintype.card I) *
      (Real.sqrt (leak (Admissible (graph G) univ) A) + Real.sqrt (spinCost A))^2 := by
  have card : Fintype.card (Sites I) = 2 * Fintype.card I := by simp [Sites,two_mul]
  obtain ⟨D,u,v⟩ := two_setting_approx (chart_two c) card A
  exact ⟨D,drawn_iff.mpr u,v⟩

assert_kernel_only spin_projection
assert_kernel_only two_setting_approx
assert_kernel_only chart_two_setting
end
end TetraStereo.Clar.Support

import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredProof

/-! # Converting the ledger to general event advantage and sample bounds -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {K : Type*} {p q r t δ : ℝ} {n d : ℕ} {P Q R : K → ℝ} {A B : K → Result}
  {x y : Result}

theorem Bounded.proper (h : Bounded n 1 x) : Proper n x :=
  ⟨h.lower,h.upper,h.paid,by simpa using h.budget⟩

theorem Ledger.common (h : Ledger δ n 1 1 1 x y) : CommonBudget δ n x y :=
  ⟨h.left.proper,h.right.proper,by simpa only [mul_one] using h.cap,
    sub_le_iff_le_add.mpr h.both⟩

theorem payoff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Side δ 1 1 1 a b c) (ht : 0 ≤ t) (d : t ≤ a-b) :
    t^2 ≤ 2*δ*c*(1+t) := by
  let u := (1+t)⁻¹
  have l : 0 ≤ u := inv_nonneg.mpr (by linarith)
  have e : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have z : u^2*b ≤ a := by
    exact (mul_le_of_le_one_left hb (pow_le_one₀ l e)).trans (by linarith only [d,ht])
  have k : (1-u^2)*t ≤ deficit a (u^2*b) := by
    apply le_trans (mul_le_mul_of_nonneg_left d (sub_nonneg.mpr (pow_le_one₀ l e)))
    rw [deficit,max_eq_left (sub_nonneg.mpr (Real.sqrt_le_sqrt z)),Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq l]
    nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,sq_nonneg (u*Real.sqrt a - Real.sqrt b),
      congrArg (fun v => u^2*v) (Real.sq_sqrt ha),congrArg (fun v => u^2*v) (Real.sq_sqrt hb)]
  have s := k.trans (h u l)
  unfold penalty u at s
  have a0 : 0 < 1+t := by linarith
  have id : (1-(1+t)⁻¹^2)*t - (1+(1+t)⁻¹^2*1-2*(1+t)⁻¹*1) = t^2/(1+t) := by
    field_simp
    ring
  exact (div_le_iff₀ a0).mp (by rw [←id]; linarith only [s])

theorem Ledger.advantage (h : Ledger δ n 1 1 1 x y) (ht : 0 ≤ t) (d : t ≤ x.accept-y.accept) :
    t^2 ≤ 2*δ*x.copies*(1+t) ∧ t^2 ≤ 2*δ*y.copies*(1+t) :=
  ⟨payoff h.left.lower h.right.lower h.first ht d,
    payoff (sub_nonneg.mpr h.right.upper) (sub_nonneg.mpr h.left.upper) h.second ht
      (by linarith only [d])⟩

theorem Ledger.prices (h : Ledger δ n 1 1 1 x y) (s : 2/3 ≤ success x y) :
    1/24 ≤ δ*x.copies ∧ 1/24 ≤ δ*y.copies := by
  unfold success at s
  obtain ⟨a,b⟩ := h.advantage (t := 1/3) (by norm_num) (by linarith)
  constructor <;> linarith

assert_kernel_only Ledger.common
assert_kernel_only Ledger.advantage
assert_kernel_only Ledger.prices

end Stored

end
end TetraStereo.Clar.Hidden

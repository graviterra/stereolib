import TetraStereo.Gaussian.PrimaryProfile
import TetraStereo.Gaussian.PrimaryReduction

/-!
# Graviterra — exact companion mixtures, including the terminal weight

Restricting a primary kernel to level h + 1 leaves an extra atom at the
last length. The truncation formula determines ranks of every element of
a regular-coefficient nilpotent thickening, not only scalar powers.
The limiting formula removes the extra atom even for unbounded lengths.
-/

noncomputable section
namespace Graviterra.Primary
open Finset Filter Topology

namespace Profile
variable (P : Profile)

/-- The final endpoint term is added to the length h + 1 coefficient. -/
def truncate (h : ℕ) (c : ℕ → ℝ) :=
  (∑ i ∈ range (h+1), P.weight i * c i) + ((h:ℝ)+1) * P.step (h+1) * c h

theorem truncate_share (h k : ℕ) (hk : k ≤ h+1) :
    P.truncate h (share k) = P.w k := by
  unfold truncate
  rw [P.sum_mix hk, share_of_le hk]
  have hn : (h:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem truncate_const (h : ℕ) (c : ℝ) :
    P.truncate h (fun _ => c) = P.w (h+1) * c := by
  unfold truncate
  rw [← sum_mul, P.sum_weight, Nat.cast_succ]
  ring

theorem truncate_add (h : ℕ) (f g : ℕ → ℝ) :
    P.truncate h (fun i => f i + g i) = P.truncate h f + P.truncate h g := by
  simp only [truncate, mul_add, sum_add_distrib]
  ring

theorem truncate_sub (h : ℕ) (f g : ℕ → ℝ) :
    P.truncate h (fun i => f i - g i) = P.truncate h f - P.truncate h g := by
  simp only [truncate, mul_sub, sum_sub_distrib]
  ring

theorem truncate_mul (h : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    P.truncate h (fun i => f i * a) = P.truncate h f * a := by
  simp only [truncate, ← mul_assoc, sum_mul, add_mul]

theorem truncate_power (h k : ℕ) (hk : k ≤ h+1) (a : ℝ) :
    P.truncate h (fun i => (1-share k i)*a) = (P.w (h+1) - P.w k)*a := by
  rw [P.truncate_mul h (fun i => 1 - share k i), P.truncate_sub h (fun _ => 1) (share k),
    P.truncate_const, mul_one, P.truncate_share h k hk]

theorem truncate_congr (h : ℕ) {f g : ℕ → ℝ} (e : ∀ i ≤ h, f i = g i) :
    P.truncate h f = P.truncate h g := by
  unfold truncate
  rw [e h le_rfl]
  congr 1
  exact sum_congr rfl fun i hi => congrArg (P.weight i * ·) (e i (Nat.le_of_lt_succ
    (mem_range.mp hi)))

theorem series_sample {f : ℕ → ℝ} {a : ℝ} (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, f i ≤ a) :
    Summable (fun i => P.weight i * f i) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (P.weight_nonneg i) (hf i))
    (fun i => mul_le_mul_of_nonneg_left (ha i) (P.weight_nonneg _))
    (P.weight_summable.mul_right a)

theorem truncate_limit {f : ℕ → ℝ} {a : ℝ} (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, f i ≤ a) :
    Tendsto (fun h => P.truncate h f) atTop (𝓝 (∑' i, P.weight i * f i)) := by
  have hpart := (P.series_sample hf ha).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hlast : Tendsto (fun h : ℕ => ((h:ℝ)+1) * P.step (h+1) * f h)
      atTop (𝓝 0) := by
    have hup : Tendsto (fun h : ℕ => ((h:ℝ)+1) * P.step (h+1) * a)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_succ, zero_mul] using
        (P.endpoint_zero.comp (tendsto_add_atTop_nat 1)).mul_const a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup ?_ ?_
    · exact fun h => mul_nonneg (mul_nonneg (by positivity) (P.step_nonneg _)) (hf h)
    · exact fun h => mul_le_mul_of_nonneg_left (ha h)
        (mul_nonneg (by positivity) (P.step_nonneg _))
  have ht := hpart.add hlast
  rw [add_zero] at ht
  exact ht

variable {R : Type*} [Ring R]

/-- Linearity of the structural rank axioms. -/
def truncatedRank (h : ℕ) (c : ℕ → RankRule R) : RankRule R where
  val x := P.truncate h fun i => (c i).val x
  zero := by simp [truncate, RankRule.zero]
  left u x hu := by simp only [fun i => (c i).left u x hu]
  right x u hu := by simp only [fun i => (c i).right x u hu]
  split x y e f h₁ h₂ h₃ h₄ := by
    simp only [fun i => (c i).split x y e f h₁ h₂ h₃ h₄]
    exact P.truncate_add _ _ _

/-- The only comparisons required are ranks of powers times constants.
The ambient ring may be a matrix ring, so the result also tests systems
of equations. The samples c i for i > h are irrelevant. -/
theorem finite_transfer (C : Thickening R) (h : ℕ) (hn : C.n^(h+1) = 0)
    (r : RankRule R) (c : ℕ → RankRule R) (coeff : R → ℝ)
    (hr : ∀ k < h+1, ∀ a ∈ C.constant,
      r.val (C.n^k*a) = (P.w (h+1) - P.w k) * coeff a)
    (hc : ∀ i ≤ h, ∀ k < h+1, ∀ a ∈ C.constant,
      (c i).val (C.n^k*a) = (1 - share k i) * coeff a)
    (x : R) :
    r.val x = P.truncate h (fun i => (c i).val x) := by
  change r.val x = (P.truncatedRank h c).val x
  apply congrFun (C.agree r (P.truncatedRank h c) _ hn _) x
  intro k hk a ha
  rw [hr k hk a ha, ← P.truncate_power h k hk.le]
  exact P.truncate_congr h fun i hi => (hc i hi k hk a ha).symm

/-- If the finite tests come from restrictions to growing primary
kernels, the terminal weight disappears from their limiting rank. -/
theorem transfer_limit {f : ℕ → ℝ} {a : ℝ} (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, f i ≤ a)
    (g : ℕ → ℝ) (hg : ∀ h, g h = P.truncate h f) :
    Tendsto g atTop (𝓝 (∑' i, P.weight i * f i)) :=
  (P.truncate_limit hf ha).congr fun h => (hg h).symm

end Profile
end Graviterra.Primary

#print axioms Graviterra.Primary.Profile.truncate_power
#print axioms Graviterra.Primary.Profile.finite_transfer
#print axioms Graviterra.Primary.Profile.transfer_limit

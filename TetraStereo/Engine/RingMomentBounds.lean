import TetraStereo.Engine.RingContactCircle

/-!
# Joint sign bounds from two ensemble averages

A lower bound on every signal contribution and a strictly larger floor
on bad states give a shifted Markov bound. The two bad masses can be
added because both channels use the same ensemble. No independence or
choice of physical signal law is assumed.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingMomentBounds

noncomputable section
variable {I : Type*} [Fintype I]

def moment (p s : I → ℝ) : ℝ := ∑ i, p i * s i
def mass (p : I → ℝ) (A : I → Prop) [DecidablePred A] : ℝ :=
  ∑ i, if A i then p i else 0

theorem channel (p s : I → ℝ) (A : I → Prop) [DecidablePred A]
    {L W : ℝ} (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (gap : L < W) (base : ∀ i, L ≤ s i) (bad : ∀ i, ¬ A i → W ≤ s i) :
    1 - mass p A ≤ (moment p s - L) / (W - L) := by
  apply (le_div_iff₀ (sub_pos.mpr gap)).mpr
  have e : (∑ i, p i * L) = L := by rw [← Finset.sum_mul, total, one_mul]
  have pointwise :
      (∑ i, (p i - (if A i then p i else 0)) * (W - L)) ≤
      ∑ i, (p i * s i - p i * L) := by
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub]
    by_cases h : A i
    · rw [if_pos h, sub_self, zero_mul]
      exact mul_nonneg (hp i) (sub_nonneg.mpr (base i))
    · rw [if_neg h, sub_zero]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (bad i h) le_rfl) (hp i)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, total, Finset.sum_sub_distrib, e] at pointwise
  exact pointwise

theorem overlap (p : I → ℝ) (A B : I → Prop) [DecidablePred A] [DecidablePred B]
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) :
    mass p A + mass p B - 1 ≤ mass p (fun i => A i ∧ B i) := by
  have bound :
      (∑ i, ((if A i then p i else 0) + (if B i then p i else 0) - p i)) ≤
      ∑ i, (if A i ∧ B i then p i else 0) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases ha : A i <;> by_cases hb : B i <;> simp [ha, hb, hp i]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, total] at bound
  exact bound

theorem joint (p s t : I → ℝ) (A B : I → Prop) [DecidablePred A] [DecidablePred B]
    {L₁ W₁ L₂ W₂ : ℝ} (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (gap₁ : L₁ < W₁) (base₁ : ∀ i, L₁ ≤ s i) (bad₁ : ∀ i, ¬ A i → W₁ ≤ s i)
    (gap₂ : L₂ < W₂) (base₂ : ∀ i, L₂ ≤ t i) (bad₂ : ∀ i, ¬ B i → W₂ ≤ t i) :
    1 - (moment p s - L₁) / (W₁ - L₁) - (moment p t - L₂) / (W₂ - L₂) ≤
      mass p (fun i => A i ∧ B i) := by
  have a := channel p s A hp total gap₁ base₁ bad₁
  have b := channel p t B hp total gap₂ base₂ bad₂
  exact le_trans (by linarith only [a,b]) (overlap p A B hp total)

assert_kernel_only channel
assert_kernel_only overlap
assert_kernel_only joint

end
end TetraStereo.Engine.RingMomentBounds

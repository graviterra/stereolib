import TetraStereo.Combinatorics.UniversalFlipCut

/-!
# Two weighted variances detect distinct cuts

For positive weights, zero variance means the vector is a multiple of
the weights with the prescribed signs. Two sign patterns cannot share
a nonzero such vector unless they are equal up to global reversal.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.CutTest

variable {I : Type*}

noncomputable section

def bit (b : Bool) : ℝ := if b then 1 else -1

def direction (a : I → ℝ) (c : I → Bool) (i : I) := a i * bit (c i)

variable [Fintype I]

def variance (a : I → ℝ) (c : I → Bool) (w : I → ℝ) : ℝ :=
  (∑ i, a i) * (∑ i, w i ^ 2 / a i) - (∑ i, w i * bit (c i))^2

theorem variance_center (a : I → ℝ) (ha : ∀ i, 0 < a i) (c : I → Bool) (w : I → ℝ)
    (t : ℝ) (ht : ∑ i, w i * bit (c i) = t * ∑ i, a i) :
    variance a c w =
      (∑ i, a i) * ∑ i, (w i - t * direction a c i)^2 / a i := by
  have eq (i : I) :
      (w i - t * direction a c i)^2 / a i =
      w i ^ 2 / a i - 2 * t * (w i * bit (c i)) + t^2 * a i := by
    have pos := ha i
    unfold direction
    cases c i <;> simp only [bit, Bool.false_eq_true,↓reduceIte] <;> field_simp <;> ring
  unfold variance
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ht]
  ring

theorem variance_nonneg (a : I → ℝ) (ha : ∀ i, 0 < a i) (h : 0 < ∑ i, a i)
    (c : I → Bool) (w : I → ℝ) : 0 ≤ variance a c w := by
  rw [variance_center a ha c w ((∑ i, w i * bit (c i)) / ∑ i, a i)
    (div_mul_cancel₀ _ h.ne').symm]
  exact mul_nonneg h.le (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (ha i).le)

theorem variance_zero (a : I → ℝ) (ha : ∀ i, 0 < a i) (h : 0 < ∑ i, a i)
    (c : I → Bool) (w : I → ℝ) (hz : variance a c w = 0) :
    ∃ t : ℝ, ∀ i, w i = t * direction a c i := by
  let t := (∑ i, w i * bit (c i)) / ∑ i, a i
  rw [variance_center a ha c w t (div_mul_cancel₀ _ h.ne').symm] at hz
  have eq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => div_nonneg (sq_nonneg _) (ha i).le)).mp ((mul_eq_zero.mp hz).resolve_left h.ne')
  refine ⟨t,fun i => ?_⟩
  have hz' := (div_eq_zero_iff.mp (eq i (Finset.mem_univ _))).resolve_right (ha i).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz')

theorem variance_direction (a : I → ℝ) (ha : ∀ i, 0 < a i) (c : I → Bool) :
    variance a c (direction a c) = 0 := by
  rw [variance_center a ha c (direction a c) 1]
  · simp [one_mul]
  rw [one_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold direction
  cases c i <;> simp [bit]

theorem variance_pair_pos (a : I → ℝ) (ha : ∀ i, 0 < a i) (h : 0 < ∑ i, a i)
    (c d : I → Bool) (ne : d ≠ c) (nr : d ≠ fun i => !(c i))
    (w : I → ℝ) (nw : w ≠ 0) : 0 < variance a c w + variance a d w := by
  have p := variance_nonneg a ha h c w
  have q := variance_nonneg a ha h d w
  by_contra! hle
  obtain ⟨r,hr⟩ := variance_zero a ha h c w (by linarith only [p,q,hle])
  obtain ⟨s,hs⟩ := variance_zero a ha h d w (by linarith only [p,q,hle])
  have rel (i : I) : r * bit (c i) = s * bit (d i) := by
    apply mul_left_cancel₀ (ha i).ne'
    simpa only [direction,mul_left_comm r (a i),mul_left_comm s (a i)] using
      (hr i).symm.trans (hs i)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nr
  have neg : r = -s := by
    have eq := rel i
    cases h₁ : c i <;> cases h₂ : d i <;> simp [h₁,h₂,bit] at hi eq <;> linarith
  have pos : r = s := by
    have eq := rel j
    cases h₁ : c j <;> cases h₂ : d j <;> simp [h₁,h₂,bit] at hj eq <;> linarith
  have z : r = 0 := by linarith only [neg,pos]
  exact nw (funext fun k => by simpa [z] using hr k)

/-- Each site receives as weight the size of its opposite side.
The total signed weight vanishes by exchanging the two indices. -/
def mass (c : I → Bool) (i : I) : ℝ := ∑ j, if c i = c j then (0:ℝ) else 1

theorem mass_pos (c : I → Bool) (hc : Split c) (i : I) : 0 < mass c i := by
  obtain ⟨j,k,hjk⟩ := hc
  apply Finset.sum_pos'
  · intro u _
    split <;> norm_num
  by_cases h : c i = c j
  · exact ⟨k,Finset.mem_univ _,by simp [h,hjk]⟩
  exact ⟨j,Finset.mem_univ _,by simp [h]⟩

theorem direction_balanced (c : I → Bool) : ∑ i, direction (mass c) c i = 0 := by
  have eq : ∑ i, direction (mass c) c i = - ∑ i, direction (mass c) c i := by
    simp only [direction,mass,Finset.sum_mul,← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    cases c i <;> cases c j <;> simp [bit]
  linarith only [eq]

assert_kernel_only variance_pair_pos
assert_kernel_only variance_direction
assert_kernel_only direction_balanced

end
end TetraStereo.Combinatorics.Universal.Flip.CutTest

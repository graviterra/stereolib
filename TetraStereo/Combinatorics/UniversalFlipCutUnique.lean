import TetraStereo.Combinatorics.UniversalFlipCutSharp

/-!
# Isolating one singular point of the whole box

With strict widths, a zero entry of a null vector permits two distinct
minimizing cuts by replacing the vector by its negative. If just one
cut matrix is singular and the entire box is positive semidefinite,
the null vector therefore has full support. Equality in the cut bound
then fixes every entry of a singular matrix.
-/

namespace TetraStereo.Combinatorics.Universal.Flip

variable {I : Type*} [Fintype I]

/-- Equality in the cut bound fixes all entries on the support. -/
theorem touch_cut {lo hi s : I → I → ℝ} (hs : Box lo hi s) (v : I → ℝ)
    (eq : form (cut lo hi (side v)) v = form s v)
    (i j : I) (pi : v i ≠ 0) (pj : v j ≠ 0) : s i j = cut lo hi (side v) i j := by
  have h (k l : I) : v k * v l * s k l ≤ v k * v l * cut lo hi (side v) k l := by
    obtain ⟨a,b⟩ := hs k l
    by_cases u : 0 < v k <;> by_cases w : 0 < v l <;> simp only [cut,side,
      u,w,decide_true,decide_false,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    · exact mul_le_mul_of_nonneg_left b (mul_nonneg u.le w.le)
    · exact mul_le_mul_of_nonpos_left a (mul_nonpos_of_nonneg_of_nonpos u.le (le_of_not_gt w))
    · exact mul_le_mul_of_nonpos_left a (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt u) w.le)
    exact mul_le_mul_of_nonneg_left b (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt u) (le_of_not_gt w))
  unfold form at eq
  have row := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    fun k _ => Finset.sum_le_sum (s := Finset.univ) (fun l _ => h k l)).mp
    (neg_inj.mp eq.symm) i (Finset.mem_univ _)
  exact mul_left_cancel₀ (mul_ne_zero pi pj) ((Finset.sum_eq_sum_iff_of_le
    fun l _ => h i l).mp row j (Finset.mem_univ _))

/-- Uniqueness among cut matrices propagates to the entire box.
Every null vector of a singular member has full support. -/
theorem unique_of_unique_cut {lo hi u : I → I → ℝ}
    (width : ∀ i j, i ≠ j → lo i j < hi i j)
    (ps : ∀ m, Box lo hi m → PSD m)
    (only : ∀ d, Split d → ¬ PD (cut lo hi d) → cut lo hi d = u)
    {s : I → I → ℝ} (hs : Box lo hi s) {v : I → ℝ} (hz : ∑ i, v i = 0)
    (ne : v ≠ 0) (null : form s v ≤ 0) : s = u ∧ ∀ i, v i ≠ 0 := by
  have ord := fun i j => (hs i j).1.trans (hs i j).2
  have first (w : I → ℝ) (hw : ∑ i, w i = 0) (nw : w ≠ 0) (low : form s w ≤ 0) :
      cut lo hi (side w) = u ∧ form (cut lo hi (side w)) w = form s w := by
    have le := form_cut_le hs w
    have ge := ps _ (cut_box lo hi ord (side w)) w hw
    exact ⟨only _ (side_split hw nw) fun pd => (le.trans low).not_gt (pd w hw nw),
      le.antisymm (low.trans ge)⟩
  obtain ⟨a,e⟩ := first v hz ne null
  have b := (first (-v) (by simp [Finset.sum_neg_distrib,hz]) (neg_ne_zero.mpr ne)
    (by simpa [form] using null)).1
  have nz (i : I) : v i ≠ 0 := by
    intro zero
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    change v j ≠ 0 at hj
    have h := congrFun (congrFun (a.trans b.symm) i) j
    have le := width i j (by rintro rfl; exact hj zero)
    rcases lt_or_gt_of_ne hj with neg | pos
    · simp [cut,side,zero,neg,neg.not_gt] at h
      exact le.ne h.symm
    simp [cut,side,zero,pos,pos.not_gt] at h
    exact le.ne h
  refine ⟨?_,nz⟩
  rw [← a]
  exact funext fun i => funext fun j => touch_cut hs v e i j (nz i) (nz j)

/-- In the witness box the prescribed corner is the *only* singular
point, even when all entries may vary continuously and independently. -/
theorem unique_singular_corner (c : I → Bool) (hc : Split c) :
    ∃ lo hi : I → I → ℝ,
      (∀ i, lo i i = 0 ∧ hi i i = 0) ∧
      (∀ i j, lo i j = lo j i ∧ hi i j = hi j i) ∧
      (∀ i j, 0 ≤ lo i j ∧ lo i j ≤ hi i j) ∧
      (∀ i j, i ≠ j → hi i j - lo i j = 2) ∧
      (∀ s, Box lo hi s → PSD s ∧ (¬ PD s ↔ s = cut lo hi c)) := by
  obtain ⟨lo,hi,diag,sym,ord,wd,ps,h⟩ := cut_irredundant c hc
  refine ⟨lo,hi,diag,sym,ord,wd,fun s hs => ⟨ps s hs,?_⟩⟩
  have only (d : I → Bool) (_hd : Split d) (bad : ¬ PD (cut lo hi d)) :
      cut lo hi d = cut lo hi c := by
    rcases (h d).mp bad with e|e
    · rw [e]
    rw [e,cut_compl]
  have widths (i j : I) (ne : i ≠ j) : lo i j < hi i j := by
    linarith only [wd i j ne]
  constructor
  · intro bad
    unfold PD at bad
    push Not at bad
    obtain ⟨v,hz,ne,null⟩ := bad
    exact (unique_of_unique_cut widths ps only hs hz ne null).1
  intro eq
  rw [eq]
  exact (h c).mpr (Or.inl rfl)

assert_kernel_only unique_of_unique_cut
assert_kernel_only unique_singular_corner

end TetraStereo.Combinatorics.Universal.Flip

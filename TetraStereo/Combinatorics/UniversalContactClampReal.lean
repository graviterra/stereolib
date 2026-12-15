import TetraStereo.Combinatorics.UniversalContactNested

/-!
# A direct upper bound from the fixed geometric mean

Project |a-b| to the closed contact band. Whenever either branch
satisfies the band, the projected value D lies between the two roots.
This is one affine inequality in the shared squared length s. Moving
to the last parameter satisfying that inequality preserves the original
branch permission all the way.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open Set

variable {s T H a b lo hi : ℝ} {P : Bool}

private theorem between_iff {x y z : ℝ} (ord : x ≤ y) :
    z ∈ Icc x y ↔ (z-x)*(z-y) ≤ 0 := by
  constructor
  · exact fun h => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.1) (sub_nonpos.mpr h.2)
  intro h
  constructor
  · by_contra! e
    exact h.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr e) (sub_neg.mpr (e.trans_le ord)))
  by_contra! e
  exact h.not_gt (mul_pos (sub_pos.mpr (ord.trans_lt e)) (sub_pos.mpr e))

theorem between_branches (ha : 0 < a) (hb : 0 < b) (ht : T < 4)
    (ca : T ≤ 4-a) (cb : T ≤ 4-b) (hs : s ≤ T) (D : ℝ) :
    D ∈ Icc (branch T a b true s) (branch T a b false s) ↔
      4*a*b*D ≤ (4-s)*(4*a*b-(a+b-D)^2) := by
  have bounds := branch_bounds ha hb ht ca cb hs
  have hm := sub_pos.mpr (hs.trans_lt ht)
  let x := branch T a b true s
  let y := branch T a b false s
  have prod : x*y = (a-b)^2 := branch_product ha hb ht ca cb hs
  have sum : (4-s)*(x+y) = (4-s)*(2*(a+b))-4*a*b := by
    rw [show x+y = _ from branch_sum ha hb ht ca cb hs,mul_sub,mul_div_cancel₀ _ hm.ne']
  have diff : (4-s)*((D-x)*(D-y)) = 4*a*b*D - (4-s)*(4*a*b-(a+b-D)^2) := by
    linear_combination (4-s)*prod - D*sum
  rw [← sub_nonpos,between_iff (bounds.1.trans bounds.2),← diff]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hm.le,
    fun h => le_of_not_gt (fun pos => h.not_gt (mul_pos hm pos))⟩

private theorem project {x y z D : ℝ} (center : D ∈ Icc x y)
    (inside : z ∈ Icc x y) (pass : z ∈ Icc lo hi) :
    max lo (min hi D) ∈ Icc x y ∧ max lo (min hi D) ∈ Icc lo hi := by
  refine ⟨⟨?_,?_⟩,le_max_left _ _,max_le (pass.1.trans pass.2) (min_le_left _ _)⟩
  · exact le_max_of_le_right (le_min (inside.1.trans pass.2) center.1)
  exact max_le (pass.1.trans inside.2) ((min_le_right _ _).trans center.2)

/-- In the zero-denominator case total division gives endpoint 4.
The inequality can only become easier if the denominator is nonpositive. -/
private theorem event_transfer {C W : ℝ} (nn : 0 ≤ C) (lt : s < 4)
    (start : C ≤ (4-s)*W) :
    s ≤ 4-C/W ∧ ∀ t, s ≤ t → t ≤ 4-C/W → C ≤ (4-t)*W := by
  rcases lt_or_ge 0 W with pos|neg
  · have bound := (div_le_iff₀ pos).mpr start
    exact ⟨by linarith only [bound],fun _ _ endpt =>
      (div_le_iff₀ pos).mp (by linarith only [endpt])⟩
  have bound := div_nonpos_of_nonneg_of_nonpos nn neg
  exact ⟨by linarith only [lt,bound],fun _ st _ =>
    start.trans (mul_le_mul_of_nonpos_right (sub_le_sub_left st _) neg)⟩

theorem clamp_transfer (ha : 0 < a) (hb : 0 < b) (hH : H ≤ T) (ht : T < 4)
    (ca : T ≤ 4-a) (cb : T ≤ 4-b) (hs : s ≤ H)
    (pass : branch T a b P s ∈ Icc lo hi) :
    let D := max lo (min hi |a-b|)
    let limit := min H (event a b D)
    s ≤ limit ∧ ∀ t : ℝ, s ≤ t → t ≤ limit → branch T a b P t ∈ Icc lo hi := by
  let D := max lo (min hi |a-b|)
  have cap := hs.trans hH
  have bounds := branch_bounds ha hb ht ca cb cap
  have inside : branch T a b P s ∈ Icc (branch T a b true s) (branch T a b false s) := by
    cases P
    · exact ⟨bounds.1.trans bounds.2,le_rfl⟩
    exact ⟨le_rfl,bounds.1.trans bounds.2⟩
  obtain ⟨between,permitted⟩ := project (show |a-b| ∈ Icc _ _ from bounds) inside pass
  have nn : 0 ≤ D := (branch_nonneg ha hb ht ca cb cap true).trans between.1
  have start := (between_branches ha hb ht ca cb cap D).mp between
  have reach := event_transfer (mul_nonneg (by positivity) nn) (cap.trans_lt ht) start
  refine ⟨le_min hs reach.1,fun t st upper => ?_⟩
  have top : t ≤ T := (upper.trans (min_le_left _ _)).trans hH
  have hit := (between_branches ha hb ht ca cb top D).mpr
    (reach.2 t st (upper.trans (min_le_right _ _)))
  have order := branch_mono ha hb ht ca cb st top
  cases P
  · exact ⟨permitted.1.trans hit.2,order.2.trans pass.2⟩
  exact ⟨pass.1.trans order.1,hit.1.trans permitted.2⟩

assert_kernel_only between_branches
assert_kernel_only clamp_transfer

end TetraStereo.Combinatorics.Universal.Flip.Fan

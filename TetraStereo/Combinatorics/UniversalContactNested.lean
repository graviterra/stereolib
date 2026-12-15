import TetraStereo.Combinatorics.UniversalContactNestedRoots

/-!
# Persistence of contact parity across feasible parameters

As the shared squared distance increases, the two possible contact
values move inward. If a particular parity works at s, then it works
at every later t where either parity is feasible. Thus on their common
local feasibility set, all contact permissions can only expand.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open Set

private theorem shrink {x y u v : ℝ} (xy : x ≤ y) (nn : 0 ≤ u) (uv : u ≤ v)
    (prod : x*y = u*v) (sum : u+v ≤ x+y) : x ≤ u ∧ v ≤ y := by
  have low : (u-x)*(u-y) ≤ 0 := by
    linarith only [prod,mul_le_mul_of_nonneg_left sum nn]
  have high : (v-x)*(v-y) ≤ 0 := by
    linarith only [prod,mul_le_mul_of_nonneg_left sum (nn.trans uv)]
  constructor
  · by_contra! lt
    exact low.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr lt) (sub_neg.mpr (lt.trans_le xy)))
  by_contra! lt
  exact high.not_gt (mul_pos (sub_pos.mpr (xy.trans_lt lt)) (sub_pos.mpr lt))

variable {s t r H a b lo hi : ℝ}

section Nested
variable (ha : 0 < a) (hb : 0 < b) (ht : H < 4) (ca : H ≤ 4-a) (cb : H ≤ 4-b)
include ha hb ht ca cb

theorem branch_mono (st : s ≤ t) (cap : t ≤ H) :
    branch H a b true s ≤ branch H a b true t ∧
      branch H a b false t ≤ branch H a b false s := by
  have left := branch_bounds ha hb ht ca cb (st.trans cap)
  have right := branch_bounds ha hb ht ca cb cap
  apply shrink (left.1.trans left.2) (branch_nonneg ha hb ht ca cb cap true) (right.1.trans right.2)
  · rw [branch_product ha hb ht ca cb (st.trans cap),branch_product ha hb ht ca cb cap]
  rw [branch_sum ha hb ht ca cb cap,branch_sum ha hb ht ca cb (st.trans cap)]
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr (cap.trans_lt ht)) (sub_le_sub_left st _)) _

/-- The later value of P lies between its own earlier value and the
later value of any Q, including when P and Q coincide. -/
theorem branch_nested (st : s ≤ t) (cap : t ≤ H) (P Q : Bool) :
    branch H a b P t ∈ uIcc (branch H a b P s) (branch H a b Q t) := by
  have ⟨low,high⟩ := branch_mono ha hb ht ca cb st cap
  have bound := branch_bounds ha hb ht ca cb cap
  have order := bound.1.trans bound.2
  cases P <;> cases Q
  · exact right_mem_uIcc
  · exact mem_uIcc_of_ge order high
  · exact mem_uIcc_of_le low order
  exact right_mem_uIcc

theorem branch_transfer (st : s ≤ t) (cap : t ≤ H) {P Q : Bool}
    (hs : branch H a b P s ∈ Icc lo hi) (hu : branch H a b Q t ∈ Icc lo hi) :
    branch H a b P t ∈ Icc lo hi :=
  uIcc_subset_Icc hs hu (branch_nested ha hb ht ca cb st cap P Q)

theorem branch_between (st : s ≤ t) (tr : t ≤ r) (cap : r ≤ H) (P : Bool) :
    branch H a b P t ∈ uIcc (branch H a b P s) (branch H a b P r) := by
  have start := branch_mono ha hb ht ca cb st (tr.trans cap)
  have finish := branch_mono ha hb ht ca cb tr cap
  cases P
  · exact mem_uIcc_of_ge finish.2 start.2
  exact mem_uIcc_of_le start.1 finish.1

/-- Even if different parities witness feasibility at the two ends,
the initial parity works on the entire interval between them. -/
theorem branch_interval (st : s ≤ t) (tr : t ≤ r) (cap : r ≤ H) {P Q : Bool}
    (hs : branch H a b P s ∈ Icc lo hi) (hr : branch H a b Q r ∈ Icc lo hi) :
    branch H a b P t ∈ Icc lo hi :=
  uIcc_subset_Icc hs (branch_transfer ha hb ht ca cb (st.trans tr) cap hs hr)
    (branch_between ha hb ht ca cb st tr cap P)

end Nested

assert_kernel_only branch_mono
assert_kernel_only branch_nested
assert_kernel_only branch_transfer
assert_kernel_only branch_between
assert_kernel_only branch_interval

end TetraStereo.Combinatorics.Universal.Flip.Fan

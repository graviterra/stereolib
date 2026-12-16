import TetraStereo.Combinatorics.FourTransport

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Spacing
variable {n m : ℕ} [NeZero n] [NeZero m] {w v : ZMod n → Bool}

/-- A match of two spaced words with an occupied site forces an affine
    match downstairs, provided the large words cannot be complements. -/
theorem reflect (hit : ∃ i, w i = true)
    (unbal : (ones w).card + (ones v).card ≠ m*n)
    (a : sparse m w ∈ views (sparse m v)) : w ∈ views v := by
  obtain ⟨b,d,e|e⟩ := has_view.mp a
  · obtain ⟨i,hi⟩ := hit
    let u := ZMod.unitsMap (dvd_mul_left n m) d
    have t : sparse m v (b + embed m i * d.val) = true := by
      change step b d (sparse m v) (embed m i) = true
      rw [← e,inside,hi]
    obtain ⟨j,hj⟩ := positive t
    let c := j-i*u.val
    have q : embed m c = b := by
      have z := reduce d c i
      change embed m (c+i*u.val) = _ at z
      rw [show c+i*u.val = j from sub_add_cancel _ _,hj] at z
      exact (add_right_cancel z).symm
    rw [← q,← equivariant] at e
    refine has_view.mpr ⟨c,u,Or.inl ?_⟩
    funext r
    have p := congrFun e (embed m r)
    simpa only [inside] using p
  have h := congrArg wt e
  rw [wt_flip,wt_step,wt_card,wt_card,same_size,same_size] at h
  exact (unbal (by exact_mod_cast (eq_sub_iff_add_eq.mp h))).elim

end Spacing

namespace Eleven
open Spacing

/-- A family of exact collisions with exactly five occupied sites on each side. -/
theorem family (m : ℕ) [NeZero m] :
    let a := sparse m x
    let b := sparse m y
    (ones a).card = 5 ∧ (ones b).card = 5 ∧
    record 5 a = record 5 b ∧ a ∉ views b ∧ parityCounts 6 a ≠ parityCounts 6 b := by
  dsimp only
  have sx := sizes.1
  have sy := sizes.2
  have same : wt x = wt y := by rw [wt_card,wt_card,sx,sy]
  have ne : wt x ≠ wt (flip x) := by rw [wt_flip,wt_card,sx];norm_num
  have eq := transport (m := m) (k := 4) (by decide) same ne
    ((one_arity (by decide) (by decide)).mp (fourBits_iff.mp equal_four))
  have none : sparse m x ∉ views (sparse m y) := by
    intro a
    exact distinct (reflect ⟨0,by decide⟩
      (by rw [sx,sy];have := NeZero.pos m;omega) a)
  rw [same_size,same_size]
  exact ⟨sx,sy,complete_record.mpr ((parity (by decide)).mpr eq),none,
    fun e => none ((minority (by decide) (by decide)
      (Or.inl (by rw [same_size,sx];decide))).mp e)⟩

/-- Exact separation of the two goals. At all lengths 11m, four sites are
    universally sufficient up to four minority bits. Five minority bits
    can require order six. Six sites always suffice up to six minority bits. -/
theorem boundary (m : ℕ) [NeZero m] :
    (∀ u v : ZMod (m*11) → Bool, (ones u).card ≤ 4 ∨ (ones (flip u)).card ≤ 4 →
      (fourBits u = fourBits v ↔ u ∈ views v)) ∧
    (∃ u v : ZMod (m*11) → Bool, (ones u).card = 5 ∧ (ones v).card = 5 ∧
      record 5 u = record 5 v ∧ u ∉ views v) ∧
    (∀ u v : ZMod (m*11) → Bool, (ones u).card ≤ 6 ∨ (ones (flip u)).card ≤ 6 →
      (parityCounts 6 u = parityCounts 6 v ↔ u ∈ views v)) := by
  obtain ⟨sx,sy,e,h,_⟩ := family m
  exact ⟨fun _ _ t => fourBits_iff.trans (sparse_four t),⟨_,_,sx,sy,e,h⟩,
    fun _ _ t => minority (by decide) (by decide) t⟩

assert_kernel_only Spacing.reflect
assert_kernel_only Spacing.transport
assert_kernel_only exact_six
assert_kernel_only equal_four
assert_kernel_only witness
assert_kernel_only family
assert_kernel_only boundary
#print axioms family
#print axioms boundary
end Eleven

end
end TetraStereo.Four

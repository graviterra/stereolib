import TetraStereo.Engine.RingRotorSplitInverseBinary

/-!
# Finite resolution of a binary clock

At a fixed separating variance the first disagreement gives an explicit
lower bound exponential in the depth. The proof uses exact scalar
differences, with no compactness argument for the response family.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Bridge

def ceiling (q : Pair) (x : ℝ) := q.v^2 + q.u^2/x
def floorFactor (p q : Pair) (x : ℝ) :=
  min ((p.u-p.v*x)^2) ((q.u-q.v*x)^2) / (1+x+x*ceiling q x)^2

namespace Channel
variable {p q : Pair} {x : ℝ} (I : Channel p q x)
include I

theorem ceiling_bound {S : ℕ → Pair} {i : ℕ} (h : symbol p q (S i)) :
    infoAt S i x ≤ ceiling q x := by
  have hx := I.pos
  have hk : infoAt S i x ≤ (S i).v^2 + (S i).u^2/x :=
    le_of_tendsto (converges S i hx) (Filter.Eventually.of_forall fun n => window_bound S i n hx)
  apply hk.trans
  rcases h with h|h
  · rw [h,ceiling,← I.equal_scale]
    have hl := (div_lt_iff₀ p.hv).mp I.lower
    have hh := (lt_div_iff₀ q.hv).mp I.upper
    rw [← I.equal_scale] at hh
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (sq_le_sq' (by linarith [p.hu,q.hu]) (hl.trans hh).le) hx.le)
  · rw [h,ceiling]

theorem floor_pos : 0 < floorFactor p q x := by
  have hx := I.pos
  have hl := (div_lt_iff₀ p.hv).mp I.lower
  have hh := (lt_div_iff₀ q.hv).mp I.upper
  have hl' : p.u-p.v*x ≠ 0 := by linarith
  have hh' : q.u-q.v*x ≠ 0 := by linarith
  unfold floorFactor ceiling
  exact div_pos (lt_min (sq_pos_of_ne_zero hl') (sq_pos_of_ne_zero hh')) (by positivity)

theorem coexpand {r : Pair} {a b : ℝ} (hr : symbol p q r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ ceiling q x) (hb' : b ≤ ceiling q x) :
    floorFactor p q x * |a-b| ≤ |step r.v x r.u a - step r.v x r.u b| := by
  have hx := I.pos
  have hd : 0 < (1+x+x*a)*(1+x+x*b) := by positivity
  have hc := ha.trans ha'
  have ht : (1+x+x*a)*(1+x+x*b) ≤ (1+x+x*ceiling q x)^2 := by
    rw [sq]
    exact mul_le_mul
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha' hx.le))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb' hx.le))
      (by positivity) (by positivity)
  have hu : min ((p.u-p.v*x)^2) ((q.u-q.v*x)^2) ≤ (r.u-r.v*x)^2 := by
    rcases hr with rfl|rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  rw [difference r hx ha hb,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (r.u-r.v*x)),
    abs_of_pos hd, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ (sq_nonneg _) hu hd ht) (abs_nonneg _)

theorem depth {S T : ℕ → Pair} (hS : ∀ i, symbol p q (S i)) (hT : ∀ i, symbol p q (T i))
    (i m : ℕ) (h : ∀ j < m, S (i+j) = T (i+j)) (hd : S (i+m) ≠ T (i+m)) :
    floorFactor p q x ^ m * (p.v * (q.u-p.u)) < |infoAt S i x - infoAt T i x| := by
  induction m generalizing i with
  | zero =>
    rw [pow_zero,one_mul,unfold_infoAt S i x I.pos,unfold_infoAt T i x I.pos]
    simp only [Nat.add_zero] at hd
    rcases hS i with hs|hs <;> rcases hT i with ht|ht
    · exact (hd (hs.trans ht.symm)).elim
    · rw [hs,ht,abs_sub_comm]
      exact lt_of_lt_of_le (I.margin (info_pos S (i+1) x I.pos).le
        (info_pos T (i+1) x I.pos).le).2 (le_abs_self _)
    · rw [hs,ht]
      exact lt_of_lt_of_le (I.margin (info_pos T (i+1) x I.pos).le
        (info_pos S (i+1) x I.pos).le).2 (le_abs_self _)
    · exact (hd (hs.trans ht.symm)).elim
  | succ m ih =>
    have he : S i = T i := h 0 (Nat.zero_lt_succ _)
    have ht := ih (i+1)
      (by intro j hj; rw [Nat.add_assoc,Nat.add_comm 1 j]; exact h (j+1) (Nat.succ_lt_succ hj))
      (by rw [Nat.add_assoc,Nat.add_comm 1 m]; exact hd)
    rw [unfold_infoAt S i x I.pos,unfold_infoAt T i x I.pos,← he,pow_succ',mul_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left ht I.floor_pos)
      (I.coexpand (hS i) (info_pos S _ x I.pos).le (info_pos T _ x I.pos).le
        (I.ceiling_bound (hS _)) (I.ceiling_bound (hT _)))

end Channel
assert_kernel_only Channel.ceiling_bound
assert_kernel_only Channel.floor_pos
assert_kernel_only Channel.coexpand
assert_kernel_only Channel.depth
end TetraStereo.Engine.RingSaddle.Inverse
end

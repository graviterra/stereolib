import TetraStereo.Engine.RingRotorSplitInversePacking

/-! # Uniform prefix recovery from a perturbed real reading -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Bridge

namespace Channel
variable {p q : Pair} {x : ℝ} (I : Channel p q x)
include I

theorem floor_lt_one : floorFactor p q x < 1 := by
  have hx := I.pos
  have hl := (div_lt_iff₀ p.hv).mp I.lower
  have hh := (lt_div_iff₀ q.hv).mp I.upper
  rw [← I.equal_scale] at hh
  have he : x * ceiling q x = x*q.v^2 + q.u^2 := by
    unfold ceiling
    field_simp
  have hu : q.u < 1+x+x*ceiling q x := by
    rw [he]
    nlinarith [mul_nonneg hx.le (sq_nonneg q.v),sq_nonneg (q.u-1)]
  unfold floorFactor
  apply (div_lt_iff₀ (sq_pos_of_pos (q.hu.trans hu))).mpr
  rw [one_mul]
  exact lt_of_le_of_lt (min_le_left _ _) (sq_lt_sq' (by linarith [p.hu]) (by linarith [q.hu]))

theorem prefix_unique (m : ℕ) {S T : ℕ → Pair}
    (hS : ∀ i, symbol p q (S i)) (hT : ∀ i, symbol p q (T i)) {y : ℝ}
    (ha : |y-infoAt S 0 x| ≤ floorFactor p q x ^ (m-1) * (p.v * (q.u-p.u))/2)
    (hb : |y-infoAt T 0 x| ≤ floorFactor p q x ^ (m-1) * (p.v * (q.u-p.u))/2) :
    ∀ j < m, S j = T j := by
  classical
  by_contra! h
  let i := Nat.find h
  have hi : i < m ∧ S i ≠ T i := Nat.find_spec h
  have hpre : ∀ j < i, S (0+j) = T (0+j) := by
    intro j hj
    simp only [Nat.zero_add]
    exact by_contra fun hn => Nat.find_min h hj ⟨hj.trans hi.1,hn⟩
  have hd := I.depth hS hT 0 i hpre (by simpa only [Nat.zero_add] using hi.2)
  have he := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one I.floor_pos.le I.floor_lt_one.le (show i ≤ m-1 by omega))
    (I.margin (le_refl 0) (le_refl 0)).1.le
  have ht := abs_sub_le (infoAt S 0 x) y (infoAt T 0 x)
  rw [abs_sub_comm (infoAt S 0 x) y] at ht
  linarith

/-- A deterministic decision rule valid even at the stated lower radius. -/
theorem prefix_read (m : ℕ) :
    ∃ D : ℝ → Fin m → Pair, ∀ S : ℕ → Pair, (∀ i, symbol p q (S i)) →
      ∀ y, |y-infoAt S 0 x| ≤ floorFactor p q x ^ (m-1) * (p.v * (q.u-p.u))/2 →
      ∀ i, D y i = S i := by
  classical
  let valid (y : ℝ) (S : ℕ → Pair) :=
    (∀ i, symbol p q (S i)) ∧
    |y-infoAt S 0 x| ≤ floorFactor p q x ^ (m-1) * (p.v * (q.u-p.u))/2
  refine ⟨fun y i => if h : ∃ S, valid y S then h.choose i else p,?_⟩
  intro S hS y hy i
  have ht : ∃ T, valid y T := ⟨S,hS,hy⟩
  simp only [dif_pos ht]
  exact I.prefix_unique m ht.choose_spec.1 hS ht.choose_spec.2 hy i i.isLt

end Channel
assert_kernel_only Channel.floor_lt_one
assert_kernel_only Channel.prefix_unique
assert_kernel_only Channel.prefix_read
end TetraStereo.Engine.RingSaddle.Inverse

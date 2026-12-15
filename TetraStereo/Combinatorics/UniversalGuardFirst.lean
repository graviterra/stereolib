import TetraStereo.Combinatorics.UniversalGuardFarey
import TetraStereo.Combinatorics.UniversalGuardDigits

/-! # The first joint decimal failures in two explicit rectangles

These are statements about exact arithmetic on the critical curve.
The independent outward boxes certify the associated spatial screens.
-/
noncomputable section
set_option exponentiation.threshold 4096
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge

def Hit (D : ℕ) (l h u v : ℝ) : Prop :=
  ∃ r ∈ Set.Icc l h, ∃ t ∈ Set.Icc u v, Grid D r ∧ Grid D t ∧ r^2+2*t*r = 1

theorem lower_grid {D : ℕ} {a b c d : ℤ} {l h u v : ℝ}
    (ha : 0 < a) (hc : 0 < c) (det : b*c-a*d = 1)
    (small : h < 1) (pos : 1/2 < l)
    (left : ratio a b < l) (right : 1/l < ratio c d)
    (hit : Hit D l h u v) : a + c < (D:ℤ) := by
  obtain ⟨r,⟨lo,hi⟩,t,_,hr,ht,e⟩ := hit
  obtain ⟨A,B,p,q,g⟩ := digits (pos.trans_le lo) (hi.trans_lt small) hr ht e
  exact lt_of_le_of_lt (shield ha hc det ((lo.trans hi).trans_lt small) (by linarith)
    left right lo (hi.trans_lt small) p (B:=B) g) q

theorem lower340 {D : ℕ} (h : Hit D (24973/25000) (24978/25000) (9/10000) (11/10000)) :
    340 ≤ D := by
  have g := lower_grid (a:=202) (b:=87) (c:=137) (d:=59) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num [ratio]) (by norm_num [ratio]) h
  omega

theorem lower1494 {D : ℕ} (h : Hit D (999/1000) (9999/10000) (1/10000) (1/1000)) :
    1494 ≤ D := by
  have g := lower_grid (a:=339) (b:=146) (c:=1154) (d:=497) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num [ratio]) (by norm_num [ratio]) h
  omega

theorem first340 : Hit 340 (24973/25000) (24978/25000) (9/10000) (11/10000) := by
  let r : ℝ := 2^339/5^146
  refine ⟨r,⟨?_,?_⟩,critical r,⟨?_,?_⟩,⟨2^679*5^194,?_⟩,
    ⟨(5^292-2^678)*5^194,?_⟩,(critical_iff (by unfold r; positivity)).mp rfl⟩ <;>
    norm_num [critical,r]

theorem first1494 : Hit 1494 (999/1000) (9999/10000) (1/10000) (1/1000) := by
  let r : ℝ := 5^643/2^1493
  refine ⟨r,⟨?_,?_⟩,critical r,⟨?_,?_⟩,⟨2*5^2137,?_⟩,
    ⟨(2^2986-5^1286)*5^851,?_⟩,(critical_iff (by unfold r; positivity)).mp rfl⟩ <;>
    norm_num [critical,r]

assert_kernel_only lower_grid
assert_kernel_only lower340
assert_kernel_only lower1494
assert_kernel_only first340
assert_kernel_only first1494
end TetraStereo.Combinatorics.Universal.Guard.Bridge

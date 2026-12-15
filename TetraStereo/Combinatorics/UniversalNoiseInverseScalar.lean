import TetraStereo.Combinatorics.UniversalNoiseHexGap

/-! # Two scalar inversions of raw opposite squared lengths

The line equation has one admissible root D. The determinant equation
has one positive root T. For every positive triple D ≥ 2T.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
open HexagonStrip Set
noncomputable section
variable {a b c s q t u p : ℝ}

def spread (a b c : ℝ) := Real.sqrt (((a-b)^2+(b-c)^2+(c-a)^2)/2)
def level (a b c : ℝ) := (a+b+c+spread a b c)/3
def gram (a b c t : ℝ) := t^2*(a+b+c)+2*t^3

theorem spread_sq (a b c : ℝ) :
    spread a b c ^ 2 = ((a-b)^2+(b-c)^2+(c-a)^2)/2 := by
  exact Real.sq_sqrt (by positivity)

theorem level_line (a b c : ℝ) :
    let d := level a b c
    (d-a)*(d-b)+(d-b)*(d-c)+(d-c)*(d-a)=0 := by
  dsimp only [level]
  linear_combination spread_sq a b c / 3

theorem level_eq (h : 0 ≤ 3*p-(a+b+c))
    (line : (p-a)*(p-b)+(p-b)*(p-c)+(p-c)*(p-a)=0) : level a b c = p := by
  have e : spread a b c = 3*p-(a+b+c) := by
    have hs : ((a-b)^2+(b-c)^2+(c-a)^2)/2 = (3*p-(a+b+c))^2 := by
      linear_combination -3*line
    rw [spread,hs,Real.sqrt_sq h]
  unfold level
  linarith only [e]

theorem slacks (a b c : ℝ) :
    let d := level a b c
    0 ≤ 2*d-b-c ∧ 0 ≤ 2*d-c-a ∧ 0 ≤ 2*d-a-b := by
  have line := level_line a b c
  let d := level a b c
  have hs : 0 ≤ 3*d-(a+b+c) := by
    dsimp only [d,level]
    linarith only [show 0 ≤ spread a b c from Real.sqrt_nonneg _]
  have eq : (3*d-(a+b+c))^2 = (d-a)^2+(d-b)^2+(d-c)^2 := by
    linear_combination 2*line
  have le (x : ℝ) (e : (d-x)^2 ≤ (3*d-(a+b+c))^2) :
      d-x ≤ 3*d-(a+b+c) := by
    by_contra! h
    nlinarith only [e,h,hs]
  change 0 ≤ 2*d-b-c ∧ 0 ≤ 2*d-c-a ∧ 0 ≤ 2*d-a-b
  exact ⟨by linarith only [le a (by linarith only [eq,sq_nonneg (d-b),sq_nonneg (d-c)])],
    by linarith only [le b (by linarith only [eq,sq_nonneg (d-a),sq_nonneg (d-c)])],
    by linarith only [le c (by linarith only [eq,sq_nonneg (d-a),sq_nonneg (d-b)])]⟩

variable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include ha hb hc

theorem gram_strict (ht : 0 < t) (lt : t < u) : gram a b c t < gram a b c u := by
  have e : gram a b c u - gram a b c t =
      (u-t)*((u+t)*(a+b+c)+2*(u^2+u*t+t^2)) := by unfold gram; ring
  apply sub_pos.mp
  rw [e]
  have hu := ht.trans lt
  exact mul_pos (sub_pos.mpr lt) (by positivity)

theorem gram_unique (ht : 0 < t) (hu : 0 < u) (e : gram a b c t = gram a b c u) : t = u := by
  rcases lt_trichotomy t u with h|h|h
  · exact ((gram_strict ha hb hc ht h).ne e).elim
  · exact h
  exact ((gram_strict ha hb hc hu h).ne e.symm).elim

theorem gram_root :
    ∃ t, 0 < t ∧ 2*t ≤ level a b c ∧ gram a b c t = a*b*c := by
  let m := (a+b+c)/6
  have hm : 0 < m := by unfold m; positivity
  have upper : a*b*c ≤ gram a b c m := by
    have eq : gram a b c m - a*b*c =
        ((a+b-2*c)^2*(4*(a+b)+c)+27*(a-b)^2*c)/108 := by unfold gram m; ring
    exact sub_nonneg.mp (eq.symm ▸ (by positivity :
      0 ≤ ((a+b-2*c)^2*(4*(a+b)+c)+27*(a-b)^2*c)/108))
  have low : gram a b c 0 < a*b*c := by simp [gram]; positivity
  have cont : Continuous (gram a b c) := by unfold gram; fun_prop
  obtain ⟨t,ht,g⟩ := intermediate_value_Icc hm.le cont.continuousOn
    (show a*b*c ∈ Icc (gram a b c 0) (gram a b c m) from ⟨low.le,upper⟩)
  refine ⟨t,lt_of_le_of_ne ht.1 (fun e => low.ne (e.symm ▸ g)),?_,g⟩
  unfold level
  have u : t ≤ (a+b+c)/6 := ht.2
  linarith only [u,show 0 ≤ spread a b c from Real.sqrt_nonneg _]

assert_kernel_only spread_sq
assert_kernel_only level_line
assert_kernel_only level_eq
assert_kernel_only slacks
assert_kernel_only gram_strict
assert_kernel_only gram_unique
assert_kernel_only gram_root
end
end TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse

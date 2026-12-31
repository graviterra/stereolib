import Mathlib.Tactic.Ring
import TetraStereo.Engine.RingProtonSignal

/-!
# Vicinal proton signal bounds on a continuous geometric domain

With coordinates in Å, let d point from the first carbon to the second,
and u and w point from the respective carbons to their hydrogens. Then
d + w - u joins the two hydrogens. The inequalities below require no
enumeration of conformers or restrictions on the rest of the molecule.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingVicinal
noncomputable section

abbrev V := ℝ × ℝ × ℝ

def dot (x y : V) : ℝ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
def sq (x : V) : ℝ := dot x x

/-- C–C length 1.52 to 1.54 Å, C–H lengths at most 1.10 Å, and
two outward axial dot products between 0 and 0.60 Å². -/
def allowed (d u w : V) : Prop :=
  (152/100)^2 ≤ sq d ∧ sq d ≤ (154/100)^2 ∧
  sq u ≤ (11/10)^2 ∧ sq w ≤ (11/10)^2 ∧
  0 ≤ -dot u d ∧ -dot u d ≤ 3/5 ∧ 0 ≤ dot w d ∧ dot w d ≤ 3/5

/-- The transverse dot product multiplied by the positive squared C–C
length is negative. Degenerate projections do not pass this strict test. -/
def obtuse (d u w : V) : Prop :=
  sq d * dot u w + (-dot u d) * dot w d < 0

def rateV (d u w : V) : ℝ := 1000000 / (sq (d+w-u))^3

theorem nonneg (x : V) : 0 ≤ sq x :=
  add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem expand (d u w : V) :
    sq (d+w-u) = sq d + sq u + sq w + 2*(-dot u d) + 2*dot w d - 2*dot u w := by
  simp only [sq, dot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

theorem positive (d u w : V) (h : allowed d u w) : 0 < sq (d+w-u) := by
  have diff : sq (w-u) = sq u + sq w - 2*dot u w := by
    simp only [sq, dot, Prod.fst_sub, Prod.snd_sub]
    ring
  obtain ⟨hd, _, _, _, hp, _, hq, _⟩ := h
  linarith only [expand d u w, diff, nonneg (w-u), hd, hp, hq]

theorem bounds (d u w : V) (h : allowed d u w) :
    sq (d+w-u) ≤ 9612/1000 ∧ (¬ obtuse d u w → sq (d+w-u) ≤ 751/100) := by
  obtain ⟨hd, hD, hu, hw, _, hp, hq, hQ⟩ := h
  constructor
  · have sum : sq (u+w) = sq u + sq w + 2*dot u w := by
      simp only [sq, dot, Prod.fst_add, Prod.snd_add]
      ring
    linarith only [expand d u w, sum, nonneg (u+w), hD, hu, hw, hp, hQ]
  · intro bad
    unfold obtuse at bad
    have pq : (-dot u d) * dot w d ≤ (3/5)*(3/5) :=
      mul_le_mul hp hQ hq (by norm_num)
    have pos : 0 < sq d := by linarith only [hd]
    have lower : -(156/1000) ≤ dot u w := by
      apply (mul_le_mul_iff_right₀ pos).mp
      linarith only [le_of_not_gt bad, hd, pq]
    linarith only [expand d u w, hD, hu, hw, hp, hQ, lower]

theorem rates (d u w : V) (h : allowed d u w) :
    1126 ≤ rateV d u w ∧ (¬ obtuse d u w → 2360 ≤ rateV d u w) := by
  have hs := positive d u w h
  have hb := bounds d u w h
  unfold rateV
  constructor
  · apply (le_div_iff₀ (pow_pos hs 3)).mpr
    linarith only [pow_le_pow_left₀ hs.le hb.1 3]
  · intro bad
    apply (le_div_iff₀ (pow_pos hs 3)).mpr
    linarith only [pow_le_pow_left₀ hs.le (hb.2 bad) 3]

assert_kernel_only nonneg
assert_kernel_only expand
assert_kernel_only positive
assert_kernel_only bounds
assert_kernel_only rates

end
end TetraStereo.Engine.RingVicinal

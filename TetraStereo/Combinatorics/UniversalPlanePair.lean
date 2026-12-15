import TetraStereo.Combinatorics.UniversalPlaneData
import TetraStereo.Combinatorics.UniversalPlaneRadical

/-!
# A single radical decides each observed distance and each collision

The contributions from both in-plane axes and the two squared heights
are rational. The remaining term is a signed multiple of the product of
the two heights. It determines their relative signs whenever both
heights are positive and the distance has been measured.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
open HexagonStrip

variable {I : Type} (F : Frame I) (i j : I)

def pairCore : ℚ :=
  max F.u 0 * (F.x i - F.x j)^2 + max F.w 0 * (F.y i - F.y j)^2 +
    max (F.h i) 0 + max (F.h j) 0

def pairRad : ℚ := max (F.h i) 0 * max (F.h j) 0

private theorem dist3 (a b c u v w : ℝ) :
    ‖(!₂[a,b,c] : V) - !₂[u,v,w]‖^2 = (a-u)^2 + (b-v)^2 + (c-w)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private theorem clip (x : ℚ) : ((max x 0 : ℚ) : ℝ) = Real.sqrt (x : ℝ) ^ 2 := by
  rw [Rat.cast_max, Rat.cast_zero, Real.sq_sqrt']

theorem pair_dist (f : I → Bool) :
    ‖F.pose f i - F.pose f j‖^2 = (F.pairCore i j : ℝ) +
      (if f i = f j then (-2 : ℝ) else 2) * Real.sqrt (F.pairRad i j) := by
  have rad : Real.sqrt (F.pairRad i j) = Real.sqrt (F.h i) * Real.sqrt (F.h j) := by
    rw [pairRad, Rat.cast_mul, clip, clip, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  rw [pose, pose, dist3, rad]
  simp only [pairCore, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, clip]
  cases f i <;> cases f j <;> simp <;> ring

private def observed (o : Ops (ℚ × ℚ)) (x : ℚ × ℚ) : Option ℚ → Bool
  | none => true
  | some d => !(o.pos (o.sub x (o.rat d))) && !(o.pos (o.sub (o.rat d) x))

private theorem observed_iff {o : Ops (ℚ × ℚ)} {v : ℚ × ℚ → ℝ} (h : Sound o v)
    (x : ℚ × ℚ) (r : Option ℚ) :
    observed o x r = true ↔ ∀ d, r = some d → v x = (d : ℝ) := by
  cases r with
  | none => simp [observed]
  | some d =>
    simp only [observed, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, h.pos,
      h.sub, h.rat, sub_pos, not_lt, Option.some.injEq, forall_eq']
    exact le_antisymm_iff.symm

variable [DecidableEq I]

def pair (r : Option ℚ) (f : I → Bool) : Bool :=
  let o := extend base (F.pairRad i j)
  let x : ℚ × ℚ := (F.pairCore i j, if f i = f j then -2 else 2)
  (decide (i = j) || o.pos x) && observed o x r

theorem pair_iff (r : Option ℚ) (f : I → Bool) :
    F.pair i j r f = true ↔ (i ≠ j → F.pose f i ≠ F.pose f j) ∧
      ∀ d, r = some d → ‖F.pose f i - F.pose f j‖^2 = (d : ℝ) := by
  let x : ℚ × ℚ := (F.pairCore i j, if f i = f j then -2 else 2)
  have eq : extVal (fun a : ℚ => (a : ℝ)) (F.pairRad i j) x =
      ‖F.pose f i - F.pose f j‖^2 := by
    rw [F.pair_dist i j f]
    by_cases h : f i = f j <;> simp [extVal, x, h]
  have h := extend_sound base_sound (F.pairRad i j)
  change ((decide (i = j) || (extend base (F.pairRad i j)).pos x) &&
    observed (extend base (F.pairRad i j)) x r) = true ↔ _
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, observed_iff h, h.pos, eq,
    sq_pos_iff, norm_ne_zero_iff, sub_ne_zero]
  by_cases e : i = j <;> simp [e]

theorem pair_parity (r : Option ℚ) (f g : I → Bool) (h : f i = f j ↔ g i = g j) :
    F.pair i j r f = F.pair i j r g := by
  simp only [pair, h]

theorem pair_forces (d : ℚ) (f g : I → Bool) (hi : 0 < F.h i) (hj : 0 < F.h j)
    (hf : F.pair i j (some d) f = true) (hg : F.pair i j (some d) g = true) :
    f i = f j ↔ g i = g j := by
  have rad : 0 < F.pairRad i j :=
    mul_pos (lt_of_lt_of_le hi (le_max_left _ _)) (lt_of_lt_of_le hj (le_max_left _ _))
  have pos : 0 < Real.sqrt (F.pairRad i j) := Real.sqrt_pos.mpr (by exact_mod_cast rad)
  have eq := (((F.pair_iff i j _ f).mp hf).2 d rfl).trans
    (((F.pair_iff i j _ g).mp hg).2 d rfl).symm
  rw [F.pair_dist i j f, F.pair_dist i j g] at eq
  by_cases a : f i = f j <;> by_cases b : g i = g j <;>
    simp [a, b] at eq ⊢ <;> linarith

theorem pair_zero (r : Option ℚ) (f g : I → Bool) (flat : F.h i ≤ 0 ∨ F.h j ≤ 0) :
    F.pair i j r f = F.pair i j r g := by
  have rad : F.pairRad i j = 0 := by
    rcases flat with hi | hj
    · simp [pairRad, max_eq_right hi]
    · simp [pairRad, max_eq_right hj]
  have eq : ‖F.pose f i - F.pose f j‖^2 = ‖F.pose g i - F.pose g j‖^2 := by
    simp [pair_dist, rad]
  have ne (u v : V) : u ≠ v ↔ 0 < ‖u-v‖^2 := by
    rw [sq_pos_iff, norm_ne_zero_iff, sub_ne_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [pair_iff, ne, eq]

assert_kernel_only pair_dist
assert_kernel_only pair_iff
assert_kernel_only pair_parity
assert_kernel_only pair_forces
assert_kernel_only pair_zero

end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame

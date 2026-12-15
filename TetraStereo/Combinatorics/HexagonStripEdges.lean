import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-!
# Clearances between straight edges

Unit edges whose distinct endpoints all have pairwise distances at least
one have squared clearance at least one half when disjoint. Even allowing
a smaller common lower bound on squared spacings gives an explicit estimate.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped InnerProductSpace

private theorem interp_sq (a b c : E) (s : ℝ) :
    ‖(1-s) • a + s • b - c‖ ^ 2 =
    (1-s) * ‖a-c‖^2 + s * ‖b-c‖^2 - s*(1-s) * ‖a-b‖^2 := by
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_smul_left,
    inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, conj_trivial]
  ring

private theorem interp_bound {a b c : E} {s z : ℝ}
    (hab : ‖a-b‖^2 = 1)
    (hac : z ≤ ‖a-c‖^2) (hbc : z ≤ ‖b-c‖^2)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    z - 1/4 ≤ ‖(1-s) • a + s • b - c‖^2 := by
  rw [interp_sq, hab]
  linarith only [mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hbc hs.1, sq_nonneg (s - 1/2)]

/-- If the four cross distances have squared lower bound z, the two unit
segments have squared clearance at least z - 1/2. -/
theorem segment_clearance {a b c d : E} {s t z : ℝ}
    (hab : ‖a-b‖^2 = 1) (hcd : ‖c-d‖^2 = 1)
    (hac : z ≤ ‖a-c‖^2) (had : z ≤ ‖a-d‖^2)
    (hbc : z ≤ ‖b-c‖^2) (hbd : z ≤ ‖b-d‖^2)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    z - 1/2 ≤ ‖((1-s) • a + s • b) - ((1-t) • c + t • d)‖^2 := by
  have hc := interp_bound hab hac hbc hs
  have hd := interp_bound hab had hbd hs
  rw [norm_sub_rev] at hc hd ⊢
  linarith only [interp_bound hcd hc hd ht]

theorem no_cross {a b c d : E} {s t : ℝ}
    (hab : ‖a-b‖^2 = 1) (hcd : ‖c-d‖^2 = 1)
    (hac : 1 ≤ ‖a-c‖) (had : 1 ≤ ‖a-d‖) (hbc : 1 ≤ ‖b-c‖) (hbd : 1 ≤ ‖b-d‖)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-s) • a + s • b ≠ (1-t) • c + t • d := by
  have sq1 : ∀ {x : ℝ}, 1 ≤ x → 1 ≤ x^2 := by
    intro x h
    nlinarith only [h, sq_nonneg (x-1)]
  have lower := segment_clearance hab hcd (sq1 hac) (sq1 had) (sq1 hbc) (sq1 hbd) hs ht
  intro he
  rw [he, sub_self, norm_zero] at lower
  norm_num at lower

theorem incident {a b d : E} {s t : ℝ}
    (hab : ‖a-b‖^2 = 1) (had : ‖a-d‖^2 = 1)
    (hbd : 1 ≤ ‖b-d‖)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : (1-s) • a + s • b = (1-t) • a + t • d) :
    s = 0 ∧ t = 0 := by
  have hr : s • (a-b) = t • (a-d) := by
    calc
      s • (a-b) = a - ((1-s) • a + s • b) := by module
      _ = a - ((1-t) • a + t • d) := by rw [h]
      _ = t • (a-d) := by module
  have hn := congrArg (fun v : E => ‖v‖^2) hr
  dsimp only at hn
  rw [norm_smul, norm_smul, mul_pow, mul_pow, hab, had,
    Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1, mul_one, mul_one] at hn
  have he : s = t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with he | he
    · exact he
    · linarith only [he, hs.1, ht.1]
  rw [he] at hr ⊢
  have h0 : t • (b-d) = 0 := by
    rw [show b-d = (a-d) - (a-b) by module, smul_sub, hr, sub_self]
  rcases smul_eq_zero.mp h0 with h0 | h0
  · exact ⟨h0, h0⟩
  · rw [h0, norm_zero] at hbd
    norm_num at hbd

assert_kernel_only segment_clearance
assert_kernel_only no_cross
assert_kernel_only incident

end TetraStereo.Combinatorics.HexagonStrip

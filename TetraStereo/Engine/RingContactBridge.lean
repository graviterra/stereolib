import TetraStereo.Engine.RingContactScale

/-!
# A reciprocal peak connects two independently scaled acquisitions

The H23(pro-R) experiment reads L and R. The H11(pro-R) experiment
reads L in reverse, S and T. We assume the two L predictions coincide
before the acquisition gains are applied. All five responses use one law.
The two gains are unknown and can differ, including between explanations.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactBridge
open RingContactAffine RingContactLaw RingContactLine RingContactScale
open RingContactExample RingContactReplay.Alkaloid
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- H11(pro-R) to H23(pro-S) on the same five aligned structures. -/
def T (x : Row) : ℝ := ↑(RingProtonSignal.signal (geom x) 29 40)

/-- This signed contrast is computed from the second acquisition. -/
def contrast (x : Row) := S x - 200 * T x

theorem contrast_mean (μ : Law Row) :
    μ.mean contrast = μ.mean S - 200 * μ.mean T := by
  unfold Law.mean contrast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem diagnostic_pos (x : Row) : 0 < L x := by
  unfold L
  norm_cast
  cases x <;> decide +kernel

theorem contrast_side : OneSide (normalized L R) (normalized contrast R) .a .d := by
  right
  intro x ha hd
  unfold det normalized contrast L S T R
  norm_cast
  cases x
  · exact (ha rfl).elim
  · decide +kernel
  · decide +kernel
  · exact (hd rfl).elim
  · decide +kernel

theorem contrast_recovers {μ : Law Row} (p : Supported μ (fun x => x = .a ∨ x = .d)) :
    TwoRatios L contrast R μ := by
  have lt : normalized L R .a < normalized L R .d := by
    unfold normalized L R
    norm_cast
    decide +kernel
  exact (two_ratios_iff reference_pos L contrast μ).mpr
    (sufficient p (Or.inl lt.ne) contrast_side)

def Target (μ : Law Row) : Prop :=
  Supported μ (fun x => x = .a ∨ x = .d) ∨ Supported μ (fun x => x = .c ∨ x = .d)

/-- The same three ratios identify every K1–K2 and every major–K2
distribution against unrestricted competitors, including the endpoints. -/
theorem three_ratios {μ ν : Law Row} (p : Target μ)
    (lr : ν.mean L / ν.mean R = μ.mean L / μ.mean R)
    (sl : ν.mean S / ν.mean L = μ.mean S / μ.mean L)
    (tl : ν.mean T / ν.mean L = μ.mean T / μ.mean L) :
    ∀ g, ν.mean g = μ.mean g := by
  have connect (H : Row → ℝ) (e : ν.mean H / ν.mean L = μ.mean H / μ.mean L) :
      ν.mean H / ν.mean R = μ.mean H / μ.mean R := by
    rw [← div_mul_div_cancel₀ (a := ν.mean H) (c := ν.mean R) (mean_pos diagnostic_pos ν).ne',
        ← div_mul_div_cancel₀ (a := μ.mean H) (c := μ.mean R) (mean_pos diagnostic_pos μ).ne',
        e, lr]
  have sr := connect S sl
  rcases p with a | c
  · refine contrast_recovers a ν lr ?_
    rw [contrast_mean, contrast_mean, sub_div, sub_div, mul_div_assoc, mul_div_assoc,
        sr, connect T tl]
  · exact (restore c).2 ν lr sr

private theorem cancel_gain {a b s t u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : a * s = b * u) (ht : a * t = b * v) : s / t = u / v := by
  rw [← mul_div_mul_left s t ha.ne', hs, ht, mul_div_mul_left _ _ hb.ne']

/-- An unknown gain for each irradiation is sufficient. No cross-calibration
is required beyond the assumed equality of the reciprocal L moments. -/
theorem reciprocal {μ ν : Law Row} (p : Target μ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (l₁ : a * ν.mean L = b * μ.mean L) (r₁ : a * ν.mean R = b * μ.mean R)
    (l₂ : c * ν.mean L = d * μ.mean L) (s₂ : c * ν.mean S = d * μ.mean S)
    (t₂ : c * ν.mean T = d * μ.mean T) :
    ∀ g, ν.mean g = μ.mean g :=
  three_ratios p (cancel_gain ha hb l₁ r₁) (cancel_gain hc hd s₂ l₂)
    (cancel_gain hc hd t₂ l₂)

assert_kernel_only contrast_mean
assert_kernel_only diagnostic_pos
assert_kernel_only contrast_side
assert_kernel_only contrast_recovers
assert_kernel_only three_ratios
assert_kernel_only reciprocal
end
end TetraStereo.Engine.RingContactBridge

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # A bond-angle obstruction on three alkene axes

Work in a real inner-product space in the convention where all three
tethers reverse the local normal. Lengths are in ångströms. The endpoints
of a tether differ by D + W or D - W according to its binary setting.
-/

namespace TetraStereo.Combinatorics.TwistedTetherAngle

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One pair of three unit normals has inner product at least -1/2. -/
theorem three_normals (v w z : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    -(1/2 : ℝ) ≤ ⟪v,w⟫_ℝ ∨ -(1/2 : ℝ) ≤ ⟪w,z⟫_ℝ ∨ -(1/2 : ℝ) ≤ ⟪z,v⟫_ℝ := by
  have nonneg := sq_nonneg ‖v + w + z‖
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hv, hw, hz,
    real_inner_comm z v] at nonneg
  by_contra! h
  linarith

def twist (H : ℝ) (v w : V) : V := (-H) • (v + w)

/-- Squared displacement when the two moving flanks use opposite normal signs. -/
theorem twist_sq (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (H : ℝ) :
    ‖twist H v w‖ ^ 2 = H ^ 2 * (2 + 2 * ⟪v,w⟫_ℝ) := by
  simp only [twist, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs,
    norm_add_sq_real, hv, hw]
  ring

/-- One flank configuration forces a cosine of at least 1/8. -/
theorem flank_cosine (u v w D : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (orth : ⟪u,v⟫_ℝ = 0) (H : ℝ) (height : H ^ 2 = 27/16)
    (close : -(1/2 : ℝ) ≤ ⟪v,w⟫_ℝ)
    (lengthPlus : ‖D + twist H v w‖ = 3/2)
    (lengthMinus : ‖D - twist H v w‖ = 3/2) :
    let b := (-(3/4) : ℝ) • u
    let t := H • v
    let W := twist H v w
    1/8 ≤ ⟪b - t, D + W⟫_ℝ / (‖b - t‖ * ‖D + W‖) ∨
    1/8 ≤ ⟪b + t, D - W⟫_ℝ / (‖b + t‖ * ‖D - W‖) := by
  let b := (-(3/4) : ℝ) • u
  let t := H • v
  let W := twist H v w
  change 1/8 ≤ ⟪b - t, D + W⟫_ℝ / (‖b - t‖ * ‖D + W‖) ∨
    1/8 ≤ ⟪b + t, D - W⟫_ℝ / (‖b + t‖ * ‖D - W‖)
  have wSq : ‖W‖ ^ 2 = (27/16 : ℝ) * (2 + 2 * ⟪v,w⟫_ℝ) := by
    dsimp only [W]
    rw [twist_sq _ _ hv hw, height]
  have large : (27/16 : ℝ) ≤ ‖W‖ ^ 2 := by linarith
  have sp := norm_add_sq_real D W
  have sm := norm_sub_sq_real D W
  change ‖D + W‖ = 3/2 at lengthPlus
  change ‖D - W‖ = 3/2 at lengthMinus
  rw [lengthPlus] at sp
  rw [lengthMinus] at sm
  have dSmall : ‖D‖ ≤ 3/4 := by nlinarith [norm_nonneg D]
  have ud := real_inner_le_norm u D
  rw [hu, one_mul] at ud
  have tw : ⟪t,W⟫_ℝ = -(‖W‖ ^ 2 / 2) := by
    simp only [t, W, twist, real_inner_smul_left, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, hv]
    rw [← show W = (-H) • (v + w) from rfl, wSq]
    nlinarith [congrArg (fun x : ℝ => x * ⟪v,w⟫_ℝ) height]
  have bd : ⟪b,D⟫_ℝ = -(3/4 : ℝ) * ⟪u,D⟫_ℝ := real_inner_smul_left ..
  have mean : ⟪b - t, D + W⟫_ℝ + ⟪b + t, D - W⟫_ℝ = 2 * ⟪b,D⟫_ℝ - 2 * ⟪t,W⟫_ℝ := by
    simp only [inner_sub_left, inner_add_left, inner_add_right, inner_sub_right]
    ring
  have bt : ⟪b,t⟫_ℝ = 0 := by simp [b, t, real_inner_smul_left, real_inner_smul_right, orth]
  have bNorm : ‖b‖ = 3/4 := by norm_num [b, norm_smul, hu]
  have tSq : ‖t‖ ^ 2 = 27/16 := by
    simpa only [t, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs] using height
  have lens : ‖b - t‖ = 3/2 ∧ ‖b + t‖ = 3/2 := by
    constructor
    · nlinarith [norm_sub_sq_real b t, norm_nonneg (b - t)]
    · nlinarith [norm_add_sq_real b t, norm_nonneg (b + t)]
  rw [lens.1, lens.2, lengthPlus, lengthMinus]
  have pos : (0 : ℝ) < (3/2) * (3/2) := by norm_num
  simp only [le_div_iff₀ pos]
  by_contra! h
  linarith only [h.1, h.2, mean, tw, bd, large, dSmall, ud]

/-- Inverting local normal conventions places any odd triangle of reversals
in the convention where all three tethers reverse their endpoint sign. -/
theorem reversed_gauge (a b c : Bool) :
    (a ^^ b ^^ c = true) ↔
      ∃ x y z : Bool, (x ^^ a ^^ y) = true ∧ (y ^^ b ^^ z) = true ∧
        (z ^^ c ^^ x) = true := by
  cases a <;> cases b <;> cases c <;> decide

/-- One of the three cyclically ordered tethers has a setting with the
specified cosine bound, for every axis and midpoint separation satisfying
its two carbon-bond length constraints. -/
theorem three_tether_obstruction (v₀ v₁ v₂ : V)
    (h₀ : ‖v₀‖ = 1) (h₁ : ‖v₁‖ = 1) (h₂ : ‖v₂‖ = 1) :
    ∃ v w : V, ((v, w) = (v₀, v₁) ∨ (v, w) = (v₁, v₂) ∨ (v, w) = (v₂, v₀)) ∧
      ∀ (u D : V) (H : ℝ), ‖u‖ = 1 → ⟪u,v⟫_ℝ = 0 → H ^ 2 = 27/16 →
        ‖D + twist H v w‖ = 3/2 → ‖D - twist H v w‖ = 3/2 →
        let b := (-(3/4) : ℝ) • u
        let t := H • v
        let W := twist H v w
        1/8 ≤ ⟪b - t, D + W⟫_ℝ / (‖b - t‖ * ‖D + W‖) ∨
        1/8 ≤ ⟪b + t, D - W⟫_ℝ / (‖b + t‖ * ‖D - W‖) := by
  rcases three_normals v₀ v₁ v₂ h₀ h₁ h₂ with close | close | close
  · exact ⟨v₀, v₁, Or.inl rfl, fun u D H hu orth hh =>
      flank_cosine u v₀ v₁ D hu h₀ h₁ orth H hh close⟩
  · exact ⟨v₁, v₂, Or.inr (Or.inl rfl), fun u D H hu orth hh =>
      flank_cosine u v₁ v₂ D hu h₁ h₂ orth H hh close⟩
  · exact ⟨v₂, v₀, Or.inr (Or.inr rfl), fun u D H hu orth hh =>
      flank_cosine u v₂ v₀ D hu h₂ h₀ orth H hh close⟩

assert_kernel_only TetraStereo.Combinatorics.TwistedTetherAngle.reversed_gauge
assert_kernel_only TetraStereo.Combinatorics.TwistedTetherAngle.three_tether_obstruction
assert_kernel_only TetraStereo.Combinatorics.TwistedTetherAngle.three_normals
assert_kernel_only TetraStereo.Combinatorics.TwistedTetherAngle.twist_sq
assert_kernel_only TetraStereo.Combinatorics.TwistedTetherAngle.flank_cosine

end TetraStereo.Combinatorics.TwistedTetherAngle

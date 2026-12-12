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

/-- Sum of the squared displacements at all three shared tethers. -/
theorem total_twist_sq (v w z : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (H : ℝ) (height : H ^ 2 = 27/16) :
    81/16 ≤ ‖twist H v w‖ ^ 2 + ‖twist H w z‖ ^ 2 + ‖twist H z v‖ ^ 2 := by
  have nonneg := sq_nonneg ‖v + w + z‖
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hv, hw, hz,
    real_inner_comm z v] at nonneg
  rw [twist_sq v w hv hw, twist_sq w z hw hz, twist_sq z v hz hv, height]
  linarith only [nonneg]

/-- With closed centre positions, the combined alignment of the three
midpoint displacements cannot exceed their sum of lengths. -/
theorem closed_alignment (u v w A B C : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (l : ℝ) (hl : 0 ≤ l) (closure : A + B + C = (-l) • (u + v + w)) :
    ⟪u + v, A⟫_ℝ + ⟪v + w, B⟫_ℝ + ⟪w + u, C⟫_ℝ ≤ ‖A‖ + ‖B‖ + ‖C‖ := by
  have cross : ⟪u + v + w, A + B + C⟫_ℝ ≤ 0 := by
    rw [closure, real_inner_smul_right]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) real_inner_self_nonneg
  have ha := neg_le_of_abs_le (abs_real_inner_le_norm w A)
  have hb := neg_le_of_abs_le (abs_real_inner_le_norm u B)
  have hc := neg_le_of_abs_le (abs_real_inner_le_norm v C)
  simp only [inner_add_right, inner_add_left] at cross ⊢
  rw [hw, one_mul] at ha
  rw [hu, one_mul] at hb
  rw [hv, one_mul] at hc
  linarith only [cross, ha, hb, hc]

private theorem tether_squares (D W : V) (hp : ‖D + W‖ = 3/2) (hm : ‖D - W‖ = 3/2) :
    ‖D‖ ^ 2 + ‖W‖ ^ 2 = 9/4 := by
  have p := norm_add_sq_real D W
  have m := norm_sub_sq_real D W
  rw [hp] at p
  rw [hm] at m
  linarith only [p, m]

private theorem three_length_sum (a b c : ℝ) (squares : a^2 + b^2 + c^2 ≤ 27/16) :
    a + b + c ≤ 9/4 := by
  have upper : (a+b+c)^2 ≤ 81/16 := by
    nlinarith only [squares, sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]
  by_contra! h
  nlinarith only [upper, mul_pos (sub_pos.mpr h) (show 0 < a+b+c+9/4 by linarith only [h])]

/-- Sum of the four normalized C-C-C angle readings across one tether:
two endpoint atoms and both settings of their common binary displacement. -/
noncomputable def tetherCosines (u u' v w D : V) (H : ℝ) : ℝ :=
  let b := (-(3/4) : ℝ) • u
  let c := ((3/4) : ℝ) • u'
  let t := H • v
  let s := H • w
  let W := twist H v w
  let cos (x y : V) := ⟪x,y⟫_ℝ / (‖x‖ * ‖y‖)
  cos (b-t) (D+W) + cos (b+t) (D-W) + cos (c+s) (-(D+W)) + cos (c-s) (-(D-W))

private theorem flank_lengths (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (orth : ⟪u,v⟫_ℝ = 0) (a H : ℝ) (ax : a^2 = 9/16) (height : H^2 = 27/16) :
    ‖a • u - H • v‖ = 3/2 ∧ ‖a • u + H • v‖ = 3/2 := by
  have k : ⟪a • u,H • v⟫_ℝ = 0 := by simp [real_inner_smul_left, real_inner_smul_right, orth]
  have a2 : ‖a • u‖ ^ 2 = 9/16 := by simpa [norm_smul, hu, sq_abs] using ax
  have h2 : ‖H • v‖ ^ 2 = 27/16 := by simpa [norm_smul, hv, sq_abs] using height
  constructor
  · nlinarith only [norm_sub_sq_real (a • u) (H • v), norm_nonneg (a • u - H • v), a2, h2, k]
  · nlinarith only [norm_add_sq_real (a • u) (H • v), norm_nonneg (a • u + H • v), a2, h2, k]

private theorem tether_cosines_eq (u u' v w D : V) (H : ℝ) (height : H^2 = 27/16)
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪u,v⟫_ℝ = 0) (ho' : ⟪u',w⟫_ℝ = 0)
    (hp : ‖D + twist H v w‖ = 3/2) (hm : ‖D - twist H v w‖ = 3/2) :
    (9/8 : ℝ) * tetherCosines u u' v w D H =
      ‖twist H v w‖^2 - (3/4 : ℝ) * ⟪u+u',D⟫_ℝ := by
  obtain ⟨ba, bb⟩ := flank_lengths u v hu hv ho (-(3/4)) H (by norm_num) height
  obtain ⟨ca, cb⟩ := flank_lengths u' w hu' hw ho' (3/4) H (by norm_num) height
  simp only [tetherCosines, norm_neg, ba, bb, ca, cb, hp, hm]
  rw [twist_sq _ _ hv hw]
  simp only [twist, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hv, hw]
  rw [real_inner_comm v w]
  ring

/-- On a closed triangular ring, the mean of the twelve actual cosines
(two settings at each end of each tether) is at least one quarter. -/
theorem closed_triene_mean_cosine (u v w x y z A B C : V) (l H : ℝ)
    (hl : 0 ≤ l) (height : H^2 = 27/16)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hux : ⟪u,x⟫_ℝ = 0) (hvy : ⟪v,y⟫_ℝ = 0) (hwz : ⟪w,z⟫_ℝ = 0)
    (closure : A + B + C = (-l) • (u+v+w))
    (ap : ‖A + twist H x y‖ = 3/2) (am : ‖A - twist H x y‖ = 3/2)
    (bp : ‖B + twist H y z‖ = 3/2) (bm : ‖B - twist H y z‖ = 3/2)
    (cp : ‖C + twist H z x‖ = 3/2) (cm : ‖C - twist H z x‖ = 3/2) :
    (1/4 : ℝ) ≤
      (tetherCosines u v x y A H + tetherCosines v w y z B H + tetherCosines w u z x C H) / 12 := by
  have total := total_twist_sq x y z hx hy hz H height
  have cap : ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 ≤ 27/16 := by
    linarith only [total, tether_squares A _ ap am, tether_squares B _ bp bm, tether_squares C _ cp cm]
  have align := (closed_alignment u v w A B C hu hv hw l hl closure).trans (three_length_sum _ _ _ cap)
  linarith only [total, align, tether_cosines_eq u v x y A H height hu hv hx hy hux hvy ap am,
    tether_cosines_eq v w y z B H height hv hw hy hz hvy hwz bp bm,
    tether_cosines_eq w u z x C H height hw hu hz hx hwz hux cp cm]

assert_kernel_only TetraStereo.Combinatorics.TwistedTetherAngle.total_twist_sq
assert_kernel_only TetraStereo.Combinatorics.TwistedTetherAngle.closed_alignment
assert_kernel_only TetraStereo.Combinatorics.TwistedTetherAngle.closed_triene_mean_cosine

end TetraStereo.Combinatorics.TwistedTetherAngle

import TetraStereo.Engine.RingOrientationTransfer

/-!
# Exact information in one contact on a bond sphere

Subtract the fixed parent from all coordinates. The unknown site y must
have both the bond length and the distance to v of an observed site x.
The maximum of any affine functional on this feasible circle is attained,
including the cases of zero radius or a constant functional. After squaring
with a sign guard, the strict test requires only rational operations for
rational data. This is a support calculation by orthogonal projection.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingContactCircle

open TetraStereo.Combinatorics.HexagonStrip
open scoped InnerProductSpace
noncomputable section

def Hit (v x y : V) := ‖y‖ = ‖x‖ ∧ ‖y - v‖ = ‖x - v‖
def foot (v x : V) := (⟪x,v⟫_ℝ / ‖v‖^2) • v
def off (v x : V) := x - foot v x
def mean (v x n : V) (b : ℝ) := b + ⟪foot v x,n⟫_ℝ
def peak (v x n : V) (b : ℝ) := mean v x n b + ‖off v x‖ * ‖off v n‖

theorem normal (v x : V) : ⟪off v x,v⟫_ℝ = 0 := by
  by_cases h : v = 0
  · simp [h]
  rw [off, inner_sub_left, foot, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)), sub_self]

theorem norm_along (v x w : V) (h : ⟪w,v⟫_ℝ = 0) :
    ‖foot v x + w‖^2 = ‖foot v x‖^2 + ‖w‖^2 := by
  rw [norm_add_sq_real, real_inner_comm, foot, real_inner_smul_right, h]
  ring

theorem decompose (v x : V) : foot v x + off v x = x := by unfold off; abel

theorem axis (v x y : V) : Hit v x y ↔ ‖y‖ = ‖x‖ ∧ ⟪y,v⟫_ℝ = ⟪x,v⟫_ℝ := by
  unfold Hit
  rw [← sq_eq_sq₀ (norm_nonneg (y-v)) (norm_nonneg (x-v)), norm_sub_sq_real,
    norm_sub_sq_real]
  constructor
  · rintro ⟨h,e⟩
    rw [h] at e
    exact ⟨h, by linarith⟩
  rintro ⟨h,e⟩
  exact ⟨h, by rw [h,e]⟩

theorem circle (v x y : V) : Hit v x y ↔
    ∃ w, ⟪w,v⟫_ℝ = 0 ∧ ‖w‖ = ‖off v x‖ ∧ y = foot v x + w := by
  rw [axis]
  have a := norm_along v x _ (normal v x)
  rw [decompose] at a
  constructor
  · rintro ⟨h,e⟩
    have f : foot v y = foot v x := by unfold foot; rw [e]
    refine ⟨off v y, normal v y, ?_, by rw [← f,decompose]⟩
    have c := norm_along v y _ (normal v y)
    rw [decompose, f, h] at c
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  rintro ⟨w,hw,l,rfl⟩
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_along _ _ _ hw,l,a]
  calc
    _ = ⟪foot v x + off v x,v⟫_ℝ := by rw [inner_add_left, hw, inner_add_left, normal]
    _ = _ := by rw [decompose]

theorem evaluate (v x n w : V) (b : ℝ) (hw : ⟪w,v⟫_ℝ = 0) :
    b + ⟪foot v x + w,n⟫_ℝ = mean v x n b + ⟪w,off v n⟫_ℝ := by
  have z : ⟪w,foot v n⟫_ℝ = 0 := by rw [foot, real_inner_smul_right, hw, mul_zero]
  rw [mean, inner_add_left, off, inner_sub_right, z]
  ring

theorem bound {v x y : V} (h : Hit v x y) (n : V) (b : ℝ) :
    b + ⟪y,n⟫_ℝ ≤ peak v x n b := by
  obtain ⟨w,hw,l,rfl⟩ := (circle v x y).mp h
  rw [evaluate _ _ _ _ _ hw, peak, ← l]
  exact add_le_add_right ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) _

theorem attain (v x n : V) (b : ℝ) :
    ∃ y, Hit v x y ∧ b + ⟪y,n⟫_ℝ = peak v x n b := by
  by_cases hz : off v n = 0
  · refine ⟨foot v x + off v x, (circle _ _ _).mpr ⟨_,normal v x,rfl,rfl⟩, ?_⟩
    rw [evaluate _ _ _ _ _ (normal v x), peak, hz]
    simp
  let k := ‖off v x‖ / ‖off v n‖
  have k0 : 0 ≤ k := by unfold k; positivity
  have kn : k * ‖off v n‖ = ‖off v x‖ :=
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)
  have hw : ⟪k • off v n,v⟫_ℝ = 0 := by rw [real_inner_smul_left, normal, mul_zero]
  refine ⟨foot v x + k • off v n, (circle _ _ _).mpr ⟨_,hw,?_,rfl⟩, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg k0, kn]
  rw [evaluate _ _ _ _ _ hw, peak, real_inner_smul_left, real_inner_self_eq_norm_sq,
    sq, ← mul_assoc, kn]

theorem forces (v x n : V) (b : ℝ) :
    (∀ y, Hit v x y → b + ⟪y,n⟫_ℝ < 0) ↔
      mean v x n b < 0 ∧ ‖off v x‖^2 * ‖off v n‖^2 < mean v x n b ^ 2 := by
  have e : (∀ y, Hit v x y → b + ⟪y,n⟫_ℝ < 0) ↔ peak v x n b < 0 := by
    obtain ⟨y,h,eq⟩ := attain v x n b
    exact ⟨fun h' => eq ▸ h' y h, fun t _ g => (bound g n b).trans_lt t⟩
  rw [e, peak, ← mul_pow]
  have h := mul_nonneg (norm_nonneg (off v x)) (norm_nonneg (off v n))
  constructor
  · intro g
    have l : ‖off v x‖ * ‖off v n‖ < -mean v x n b := by linarith
    exact ⟨by linarith, by simpa only [neg_sq] using
      (sq_lt_sq₀ h (h.trans l.le)).mpr l⟩
  rintro ⟨a,c⟩
  have l := (sq_lt_sq₀ h (neg_nonneg.mpr a.le)).mp (by rw [neg_sq]; exact c)
  linarith

def slope (a b c : V) := -cp (b-a) (c-a)

theorem affine (a b c y : V) :
    det (a-y) (b-y) (c-y) = det a b c + ⟪y,slope a b c⟫_ℝ := by
  simp [det, slope, cp, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem exact_contact (v x a b c : V) :
    (∀ y, Hit v x y → det (a-y) (b-y) (c-y) < 0) ↔
      mean v x (slope a b c) (det a b c) < 0 ∧
      ‖off v x‖^2 * ‖off v (slope a b c)‖^2 < mean v x (slope a b c) (det a b c) ^ 2 := by
  simp only [affine]
  exact forces _ _ _ _

assert_kernel_only normal
assert_kernel_only norm_along
assert_kernel_only decompose
assert_kernel_only axis
assert_kernel_only circle
assert_kernel_only evaluate
assert_kernel_only bound
assert_kernel_only attain
assert_kernel_only forces
assert_kernel_only affine
assert_kernel_only exact_contact

end
end TetraStereo.Engine.RingContactCircle

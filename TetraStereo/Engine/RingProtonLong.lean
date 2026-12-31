import TetraStereo.Engine.RingProtonBounds

/-!
# Lower distance bounds forcing the two diol readings

In the deposited heavy-atom frame keep H8B and H3B fixed. Upper bounds
on the modeled C–H lengths restrict H1A and H2A to two closed balls.
A lower bound on each selected H–H distance then forces the corresponding
ordered determinant to be negative. These pointwise geometric results
make no assumption about how distances are obtained.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingProtonLong

open RingDiolCrystal RingDiolRelative RingDiolContacts
open TetraStereo.Combinatorics.HexagonStrip (V det)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem atom23 : ref 23 = v3 6378861600 12003138000 338200840 := by
  have e := coords 23 6378861600 12003138000 338200840 (by decide +kernel)
  norm_num at e
  exact e

theorem atom15 : ref 15 = v3 4350981600 15526639800 2162623720 := by
  have e := coords 15 4350981600 15526639800 2162623720 (by decide +kernel)
  norm_num at e
  exact e

/-- H1A–H8B. The squared bond and contact slacks enter the certificate
with respective weights 3.39 × 10⁹ and 1.23 × 10⁹. -/
theorem first_long (x : V) (bond : ‖x - ref 0‖ ≤ ‖ref 12 - ref 0‖)
    (hit : 2603000000 ≤ ‖x - ref 23‖) :
    det (ref 8 - x) (ref 1 - x) (ref 7 - x) < 0 := by
  have hb := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr bond
  have hc := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2603000000) (norm_nonneg _)).mpr hit
  rw [mag, mag, atom0, atom12] at hb
  rw [mag, atom23] at hc
  rw [atom8, atom1, atom7]
  have cert := add_nonneg (add_nonneg
    (sq_nonneg (4320000000 * x 0 - 28311294552092023210))
    (sq_nonneg (4320000000 * x 1 - 62672441588017587360)))
    (sq_nonneg (4320000000 * x 2 - 4492011619721968800))
  simp [det, v3] at hb hc ⊢
  ring_nf at hb hc cert ⊢
  linarith only [hb, hc, cert]

/-- H2A–H3B. The two weights are 3.3 × 10⁹ and 1.2 × 10⁹. -/
theorem second_long (y : V) (bond : ‖y - ref 1‖ ≤ ‖ref 13 - ref 1‖)
    (hit : 2562000000 ≤ ‖y - ref 15‖) :
    det (ref 9 - y) (ref 0 - y) (ref 2 - y) < 0 := by
  have hb := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr bond
  have hc := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2562000000) (norm_nonneg _)).mpr hit
  rw [mag, mag, atom1, atom13] at hb
  rw [mag, atom15] at hc
  rw [atom9, atom0, atom2]
  have cert := add_nonneg (add_nonneg
    (sq_nonneg (4200000000 * y 0 - 25616734100972936030))
    (sq_nonneg (4200000000 * y 1 - 61468571726157165360)))
    (sq_nonneg (4200000000 * y 2 - 2167875228649382400))
  simp [det, v3] at hb hc ⊢
  ring_nf at hb hc cert ⊢
  linarith only [hb, hc, cert]

theorem first_max (x : V) (bond : ‖x - ref 0‖ ≤ ‖ref 12 - ref 0‖) :
    ‖x - ref 23‖ ≤ 3087000000 := by
  have a : ‖ref 12 - ref 0‖ ≤ 1000000000 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1000000000)).mp
    rw [mag, atom12, atom0]
    norm_num [v3, Matrix.cons_val_two]
  have b : ‖ref 0 - ref 23‖ ≤ 2087000000 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2087000000)).mp
    rw [mag, atom0, atom23]
    norm_num [v3, Matrix.cons_val_two]
  linarith only [bond, a, b, norm_sub_le_norm_sub_add_norm_sub x (ref 0) (ref 23)]

theorem second_max (y : V) (bond : ‖y - ref 1‖ ≤ ‖ref 13 - ref 1‖) :
    ‖y - ref 15‖ ≤ 3083000000 := by
  have a : ‖ref 13 - ref 1‖ ≤ 1000200000 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1000200000)).mp
    rw [mag, atom13, atom1]
    norm_num [v3, Matrix.cons_val_two]
  have b : ‖ref 1 - ref 15‖ ≤ 2082800000 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2082800000)).mp
    rw [mag, atom1, atom15]
    norm_num [v3, Matrix.cons_val_two]
  linarith only [bond, a, b, norm_sub_le_norm_sub_add_norm_sub y (ref 1) (ref 15)]

theorem observed :
    2856680000 < ‖ref 12 - ref 23‖ ∧ 2869780000 < ‖ref 13 - ref 15‖ := by
  constructor
  · apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2856680000) (norm_nonneg _)).mp
    rw [mag, atom12, atom23]
    norm_num [v3, Matrix.cons_val_two]
  · apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2869780000) (norm_nonneg _)).mp
    rw [mag, atom13, atom15]
    norm_num [v3, Matrix.cons_val_two]

assert_kernel_only atom23
assert_kernel_only atom15
assert_kernel_only first_long
assert_kernel_only second_long
assert_kernel_only first_max
assert_kernel_only second_max
assert_kernel_only observed

end TetraStereo.Engine.RingProtonLong

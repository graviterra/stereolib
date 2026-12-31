import TetraStereo.Engine.RingDiolRelative

/-!
# One remote contact fixes the ordered hand of each diol carbon

Fix the heavy sites in the frame of the deposited coordinates. Allow H to
move anywhere in the entire closed ball of the modeled C–H radius. For C1
a short H1A–C5 distance suffices. For C2 a long H2A–O1 distance suffices.
The proof uses exact sums of squares over the reals. The contact bounds
are convenient sufficient thresholds, with no optimality assertion.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingDiolContacts

open RingDiolCrystal RingDiolRelative
open TetraStereo.Combinatorics.HexagonStrip (V det)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem mag (u v : V) :
    ‖u - v‖ ^ 2 = (u 0 - v 0)^2 + (u 1 - v 1)^2 + (u 2 - v 2)^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

noncomputable def v3 (x y z : ℝ) : V := WithLp.toLp 2 ![x,y,z]

theorem coords (i : Idx) (x y z : ℚ) (eq : pts original i = ⟨x,y,z⟩) :
    ref i = v3 x y z := by
  ext j
  change (RingAlkenePlanarity.scalar (pts original) (i,j) : ℝ) = v3 x y z j
  fin_cases j <;> simp [RingAlkenePlanarity.scalar, eq, v3]

theorem atom0 : ref 0 = v3 6252567120 13698419910 1547268843 := by
  have e := coords 0 6252567120 13698419910 1547268843 (by decide +kernel)
  norm_num at e
  exact e

theorem atom1 : ref 1 = v3 5160247200 14388062570 618069792 := by
  have e := coords 1 5160247200 14388062570 618069792 (by decide +kernel)
  norm_num at e
  exact e

theorem atom2 : ref 2 = v3 3989264400 15050171150 1374057266 := by
  have e := coords 2 3989264400 15050171150 1374057266 (by decide +kernel)
  norm_num at e
  exact e

theorem atom3 : ref 3 = v3 2891002320 14057008280 1853123410 := by
  have e := coords 3 2891002320 14057008280 1853123410 (by decide +kernel)
  norm_num at e
  exact e

theorem atom4 : ref 4 = v3 3617737920 12914774180 2496790972 := by
  have e := coords 4 3617737920 12914774180 2496790972 (by decide +kernel)
  norm_num at e
  exact e

theorem atom5 : ref 5 = v3 4083584400 11895583000 1779432860 := by
  have e := coords 5 4083584400 11895583000 1779432860 (by decide +kernel)
  norm_num at e
  exact e

theorem atom6 : ref 6 = v3 5427738720 11290908790 2061008330 := by
  have e := coords 6 5427738720 11290908790 2061008330 (by decide +kernel)
  norm_num at e
  exact e

theorem atom7 : ref 7 = v3 6450450480 12184045510 1308356323 := by
  have e := coords 7 6450450480 12184045510 1308356323 (by decide +kernel)
  norm_num at e
  exact e

theorem atom8 : ref 8 = v3 7534470240 14336651280 1365059262 := by
  have e := coords 8 7534470240 14336651280 1365059262 (by decide +kernel)
  norm_num at e
  exact e

theorem atom9 : ref 9 = v3 5788607040 15424247440 (-154517448) := by
  have e := coords 9 5788607040 15424247440 (-154517448) (by decide +kernel)
  norm_num at e
  exact e

theorem atom12 : ref 12 = v3 5975172000 13827270800 2499273180 := by
  have e := coords 12 5975172000 13827270800 2499273180 (by decide +kernel)
  norm_num at e
  exact e

theorem atom13 : ref 13 = v3 4790512800 13700355900 (-6981210) := by
  have e := coords 13 4790512800 13700355900 (-6981210) (by decide +kernel)
  norm_num at e
  exact e

theorem observed :
    ‖ref 12 - ref 4‖ < 2550000000 ∧ 3120000000 < ‖ref 13 - ref 8‖ := by
  constructor
  · apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2550000000)).mp
    rw [mag, atom12, atom4]
    norm_num [v3, Matrix.cons_val_two]
  · apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 3120000000) (norm_nonneg _)).mp
    rw [mag, atom13, atom8]
    norm_num [v3, Matrix.cons_val_two]

/-- In 10⁻⁹ Å units, take the nonnegative slack in the squared C1–H bound
times 1.7 × 10⁹ and in the squared H–C5 bound times 10⁹. Their sum with the
determinant is a strictly negative constant minus a sum of three squares
divided by 10.8 × 10⁹. -/
theorem first_contact (h : V) (bond : ‖h - ref 0‖ ≤ ‖ref 12 - ref 0‖)
    (contact : ‖h - ref 4‖ ≤ 2550000000) :
    det (ref 8 - h) (ref 1 - h) (ref 7 - h) < 0 := by
  have hb := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr bond
  have hc := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2550000000)).mpr contact
  rw [mag, mag, atom0, atom12] at hb
  rw [mag, atom4] at hc
  rw [atom8, atom1, atom7]
  have cert := add_nonneg (add_nonneg
    (sq_nonneg (5400000000 * h 0 - 30105093062492023210))
    (sq_nonneg (5400000000 * h 1 - 71729050132217587360)))
    (sq_nonneg (5400000000 * h 2 - 5087798940781968800))
  simp [det, v3] at hb hc ⊢
  ring_nf at hb hc cert ⊢
  linarith only [hb, hc, cert]

/-- Here the contact gives a lower bound. The two nonnegative slacks
enter with weights 3.8 × 10⁹ and 1.1 × 10⁹ respectively. -/
theorem second_contact (h : V) (bond : ‖h - ref 1‖ ≤ ‖ref 13 - ref 1‖)
    (contact : 3120000000 ≤ ‖h - ref 8‖) :
    det (ref 9 - h) (ref 0 - h) (ref 2 - h) < 0 := by
  have hb := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr bond
  have hc := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3120000000) (norm_nonneg _)).mpr contact
  rw [mag, mag, atom1, atom13] at hb
  rw [mag, atom8] at hc
  rw [atom9, atom0, atom2]
  have cert := add_nonneg (add_nonneg
    (sq_nonneg (5400000000 * h 0 - 24643502612972936030))
    (sq_nonneg (5400000000 * h 1 - 81579937000157165360)))
    (sq_nonneg (5400000000 * h 2 - 4973111572249382400))
  simp [det, v3] at hb hc ⊢
  ring_nf at hb hc cert ⊢
  linarith only [hb, hc, cert]

assert_kernel_only mag
assert_kernel_only coords
assert_kernel_only atom0
assert_kernel_only atom1
assert_kernel_only atom2
assert_kernel_only atom3
assert_kernel_only atom4
assert_kernel_only atom5
assert_kernel_only atom6
assert_kernel_only atom7
assert_kernel_only atom8
assert_kernel_only atom9
assert_kernel_only atom12
assert_kernel_only atom13
assert_kernel_only observed
assert_kernel_only first_contact
assert_kernel_only second_contact

end TetraStereo.Engine.RingDiolContacts

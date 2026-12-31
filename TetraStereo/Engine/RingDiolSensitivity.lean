import TetraStereo.Engine.RingDiolChoice

/-!
# The unique pair depends on the central coordinates

A deterministic perturbation of C1 and its riding H1A by the same vector
leaves both C–H lengths unchanged. Recompute each extra distance at the
perturbed sites. A formerly insufficient choice becomes sufficient, while
the original winner still works. Other bonds touching C1 need not have
their old lengths. This is not a crystallographic uncertainty model.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingDiolSensitivity

open RingDiolRelative RingDiolContacts RingDiolChoice
open TetraStereo.Combinatorics.HexagonStrip (V det)

noncomputable def shift : V := v3 (-754560) 215110 1008397
noncomputable def c : V := ref 0 + shift
noncomputable def h : V := ref 12 + shift

/-- Units are 10⁻⁹ Å. The component bounds are C1's printed fractional
standard uncertainties (14,6,17) × 10⁻⁵ scaled by the three cell lengths. -/
theorem small :
    |shift 0| < 14 * 94320 ∧ |shift 1| < 6 * 215110 ∧ |shift 2| < 17 * 77569 ∧
    ‖shift‖ < 1278000 ∧ ‖h - c‖ = ‖ref 12 - ref 0‖ := by
  have m := mag shift 0
  rw [sub_zero] at m
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [shift, v3]
  · norm_num [shift, v3]
  · norm_num [shift, v3, Matrix.cons_val_two]
  · apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1278000)).mp
    rw [m]
    norm_num [shift, v3, Matrix.cons_val_two]
  · rw [h,c,add_sub_add_right_eq_sub]

set_option maxHeartbeats 8000000

theorem new_target (x : V) (bond : ‖x - c‖ = ‖h - c‖)
    (contact : ‖x - ref 9‖ = ‖h - ref 9‖) :
    det (ref 8 - x) (ref 1 - x) (ref 7 - x) < 0 := by
  have hb := congrArg (fun a : ℝ => a^2) bond
  have hc := congrArg (fun a : ℝ => a^2) contact
  have cert := add_nonneg (add_nonneg
    (sq_nonneg (5460000000 * x 0 - 36801894177692023210))
    (sq_nonneg (5460000000 * x 1 - 70185024969817587360)))
    (sq_nonneg (5460000000 * x 2 - 7169468549621968800))
  simp only [mag, c, h, shift, atom0, atom12, atom9] at hb hc
  rw [atom8, atom1, atom7]
  simp [v3, det] at hb hc ⊢
  ring_nf at hb hc cert ⊢
  linarith only [hb, hc, cert]

theorem kept_target (x : V) (bond : ‖x - c‖ = ‖h - c‖)
    (contact : ‖x - ref 4‖ = ‖h - ref 4‖) :
    det (ref 8 - x) (ref 1 - x) (ref 7 - x) < 0 := by
  have hb := congrArg (fun a : ℝ => a^2) bond
  have hc := congrArg (fun a : ℝ => a^2) contact
  have cert := add_nonneg (add_nonneg
    (sq_nonneg (5400000000 * x 0 - 30102527558492023210))
    (sq_nonneg (5400000000 * x 1 - 71729781506217587360)))
    (sq_nonneg (5400000000 * x 2 - 5091227490581968800))
  simp only [mag, c, h, shift, atom0, atom12, atom4] at hb hc
  rw [atom8, atom1, atom7]
  simp [v3, det] at hb hc ⊢
  ring_nf at hb hc cert ⊢
  linarith only [hb, hc, cert]

theorem kept_second (y : V) (bond : ‖y - ref 1‖ = ‖ref 13 - ref 1‖)
    (contact : ‖y - ref 8‖ = ‖ref 13 - ref 8‖) :
    det (ref 9 - y) (c - y) (ref 2 - y) < 0 := by
  have hb := congrArg (fun a : ℝ => a^2) bond
  have hc := congrArg (fun a : ℝ => a^2) contact
  have cert := add_nonneg (add_nonneg
    (sq_nonneg (5400000000 * y 0 - 24642796583857600360))
    (sq_nonneg (5400000000 * y 1 - 81580598050541117600)))
    (sq_nonneg (5400000000 * y 2 - 4972442252648709600))
  simp only [mag, atom1, atom13, atom8] at hb hc
  rw [atom9, c, shift, atom0, atom2]
  simp [v3, det] at hb hc ⊢
  ring_nf at hb hc cert ⊢
  linarith only [hb, hc, cert]

def After (t : Idx) : Prop :=
  ∀ x y : V, ‖x - c‖ = ‖h - c‖ → ‖y - ref 1‖ = ‖ref 13 - ref 1‖ →
    ‖x - ref t‖ = ‖h - ref t‖ → ‖y - ref 8‖ = ‖ref 13 - ref 8‖ →
    det (ref 8 - x) (ref 1 - x) (ref 7 - x) < 0 ∧ det (ref 9 - y) (c - y) (ref 2 - y) < 0

theorem change_of_choice :
    Solves (.atA 4) (.atB 8) ∧ ¬ Solves (.atA 9) (.atB 8) ∧ After 4 ∧ After 9 := by
  refine ⟨sufficient, ?_, fun x y b d u v => ⟨kept_target x b u, kept_second y d v⟩,
    fun x y b d u v => ⟨new_target x b u, kept_second y d v⟩⟩
  rw [unique_pair]
  decide

assert_kernel_only small
assert_kernel_only new_target
assert_kernel_only kept_target
assert_kernel_only kept_second
assert_kernel_only change_of_choice

end TetraStereo.Engine.RingDiolSensitivity

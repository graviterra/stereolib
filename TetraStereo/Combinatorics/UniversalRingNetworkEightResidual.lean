import TetraStereo.Combinatorics.UniversalRingNetworkEightLock
import TetraStereo.Combinatorics.UniversalRingNetworkForkLockOrder

/-!
# A product identity in the measured distances of the braced network

Release only u-v. A common registration of the six frame sites makes
each sum of two squared distances into twice a squared displacement
plus a known constant. Eliminating the registration gives an identity
solely in entries of the measured table.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
open HexagonStrip Flex UniversalStereo.Path Site

private theorem coord (x y : V) :
    ‖x-y‖^2 = (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc]

private theorem bisector_u (x : V) :
    ‖x-base a‖^2 + ‖x-base b‖^2 - 2 = 2 * ‖x-base u‖^2 := by
  norm_num [coord,base,Matrix.cons_val_two]
  ring

private theorem bisector_v (x : V) :
    ‖x-base c‖^2 + ‖x-base d‖^2 - 8 = 2 * ‖x-base v‖^2 := by
  norm_num [coord,base,Matrix.cons_val_two]
  ring

variable {q : Site → V} (h : Locked released base q) (inj : Function.Injective q)
include h inj

/-- Both offsets are measured in the same registered copy, even when
the two moving sites have both left their central positions. -/
theorem measurement_registration :
    ∃ T : Motion, (∀ i, i ≠ u → i ≠ v → T (q i) = base i) ∧
      table q (u,a) + table q (u,b) - 2 = 2 * ‖T (q u)-base u‖^2 ∧
      table q (v,c) + table q (v,d) - 8 = 2 * ‖T (q v)-base v‖^2 ∧
      18 * (table q (u,v) - 9) = ‖T (q u)-base u‖^2 * ‖T (q v)-base v‖^2 := by
  obtain ⟨T,fix⟩ := frame_registration_released h (inj.ne (by decide)) (inj.ne (by decide))
  have transport (i j : Site) : table q (i,j) = ‖T (q i)-T (q j)‖^2 := by
    simp only [table,← dist_eq_norm,T.dist_eq]
  have frame (i j : Site) (ju : j ≠ u) (jv : j ≠ v) :
      table q (i,j) = ‖T (q i)-base j‖^2 := by rw [transport,fix _ ju jv]
  have spoke (i j : Site) (e : released i j) (ju : j ≠ u) (jv : j ≠ v) :
      ‖T (q i)-base j‖^2 = sq i j :=
    (frame i j ju jv).symm.trans ((h i j e).trans (base_sq i j))
  refine ⟨T,fix,?_,?_,?_⟩
  · rw [frame u a (by decide) (by decide),frame u b (by decide) (by decide),bisector_u]
  · rw [frame v c (by decide) (by decide),frame v d (by decide) (by decide),bisector_v]
  have eq := Fork.axis_residual (A := 1) (B := 2) (L := 3) (U := T (q u)) (W := T (q v))
    (by norm_num) (by norm_num)
    ((spoke u c (by decide) (by decide) (by decide)).trans (by norm_num [sq]))
    ((spoke u d (by decide) (by decide) (by decide)).trans (by norm_num [sq]))
    ((spoke v a (by decide) (by decide) (by decide)).trans (by norm_num [sq]))
    ((spoke v b (by decide) (by decide) (by decide)).trans (by norm_num [sq]))
  rw [transport]
  norm_num [base] at eq ⊢
  exact eq

theorem measurement_identity :
    72 * (table q (u,v) - 9) =
      (table q (u,a) + table q (u,b) - 2) * (table q (v,c) + table q (v,d) - 8) := by
  obtain ⟨_,_,a',b',eq⟩ := measurement_registration h inj
  rw [a',b']
  linarith only [eq]

theorem measurement_nonneg :
    0 ≤ table q (u,a) + table q (u,b) - 2 ∧ 0 ≤ table q (v,c) + table q (v,d) - 8 := by
  obtain ⟨_,_,a',b',_⟩ := measurement_registration h inj
  rw [a',b']
  constructor <;> positivity

theorem released_lower_bound : 9 ≤ table q (u,v) := by
  have nn := measurement_nonneg h inj
  have nonneg := mul_nonneg nn.1 nn.2
  rw [← measurement_identity h inj] at nonneg
  linarith only [nonneg]

/-- A small discrepancy forces at least one measured factor to be
small. The estimate is exact when both factors are equal. -/
theorem measurement_bound :
    min (table q (u,a) + table q (u,b) - 2) (table q (v,c) + table q (v,d) - 8) ^ 2 ≤
      72 * (table q (u,v) - 9) := by
  obtain ⟨x,y⟩ := measurement_nonneg h inj
  rw [measurement_identity h inj,pow_two]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min x y) x

/-- The entire slack of the minimum estimate is the smaller factor
times the absolute difference of the two factors. -/
theorem measurement_slack :
    let x := table q (u,a) + table q (u,b) - 2
    let y := table q (v,c) + table q (v,d) - 8
    72 * (table q (u,v) - 9) - min x y ^ 2 = min x y * |x-y| := by
  intro x y
  rw [measurement_identity h inj]
  change x*y - min x y ^ 2 = min x y * |x-y|
  rcases le_total x y with e|e
  · rw [min_eq_left e,abs_of_nonpos (sub_nonpos.mpr e)]
    ring
  rw [min_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)]
  ring

theorem measurement_sharp :
    let x := table q (u,a) + table q (u,b) - 2
    let y := table q (v,c) + table q (v,d) - 8
    min x y ^ 2 = 72 * (table q (u,v) - 9) ↔ min x y = 0 ∨ x = y := by
  intro x y
  rw [eq_comm,← sub_eq_zero,measurement_slack h inj,mul_eq_zero,abs_eq_zero,sub_eq_zero]

/-- In actual lengths, at least one registered site has fourth power
of its displacement bounded by 18 times the squared-length excess. -/
theorem displacement_bound :
    ∃ T : Motion, (∀ i, i ≠ u → i ≠ v → T (q i) = base i) ∧
      min ‖T (q u)-base u‖ ‖T (q v)-base v‖ ^ 4 ≤ 18 * (table q (u,v) - 9) := by
  obtain ⟨T,fix,_,_,eq⟩ := measurement_registration h inj
  refine ⟨T,fix,?_⟩
  rw [eq,show (4 : ℕ) = 2 * 2 by decide,pow_mul,pow_two]
  have nn := le_min (norm_nonneg (T (q u)-base u)) (norm_nonneg (T (q v)-base v))
  exact mul_le_mul (pow_le_pow_left₀ nn (min_le_left _ _) 2)
    (pow_le_pow_left₀ nn (min_le_right _ _) 2) (sq_nonneg _) (sq_nonneg _)

assert_kernel_only displacement_bound
assert_kernel_only measurement_slack
assert_kernel_only measurement_sharp
assert_kernel_only measurement_registration
assert_kernel_only measurement_identity
assert_kernel_only measurement_nonneg
assert_kernel_only released_lower_bound
assert_kernel_only measurement_bound

end TetraStereo.Combinatorics.RingBoundary.Network.Eight

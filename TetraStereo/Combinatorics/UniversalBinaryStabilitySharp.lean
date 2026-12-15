import TetraStereo.Combinatorics.UniversalBinaryStabilityGap
import TetraStereo.Combinatorics.UniversalHingeCircleFrame

/-!
# Exact angular robustness for two incident bonds of the same length

The sum and difference are orthogonal. Move the center against the sum,
and move the two endpoints along opposite diagonals of this orthogonal
frame. This meets the uniform bound up to and including the first loss
of strict obtuseness. The antipodal case uses any perpendicular axis.
-/

namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

private theorem unit_axis {x : V} (h : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 ∧ ‖x‖ • (‖x‖⁻¹ • x) = x := by
  have ne := norm_ne_zero_iff.mpr h
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ ne]
  · rw [smul_smul,mul_inv_cancel₀ ne,one_smul]

private theorem sum_axis {s d : V} (hd : d ≠ 0) (h : ⟪s,d⟫_ℝ = 0) :
    ∃ q : V, ‖q‖ = 1 ∧ ⟪q,d⟫_ℝ = 0 ∧ ‖s‖ • q = s := by
  by_cases z : s = 0
  · obtain ⟨F⟩ := Hinge.circleFrame_exists d hd
    exact ⟨F.u,F.u_unit,by rw [real_inner_comm,F.du],by simp [z]⟩
  obtain ⟨n,e⟩ := unit_axis z
  exact ⟨_,n,by rw [real_inner_smul_left,h,mul_zero],e⟩

private theorem axes {u v : V} (e : ‖u‖ = ‖v‖) (d : u-v ≠ 0) :
    ∃ q t : V, ‖q‖ = 1 ∧ ‖t‖ = 1 ∧ ⟪q,t⟫_ℝ = 0 ∧
      ‖u+v‖ • q = u+v ∧ ‖u-v‖ • t = u-v := by
  have h : ⟪u+v,u-v⟫_ℝ = 0 := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm v u,e]
    ring
  obtain ⟨q,n,p,a⟩ := sum_axis d h
  obtain ⟨m,b⟩ := unit_axis d
  exact ⟨q,_,n,m,by rw [real_inner_smul_right,p,mul_zero],a,b⟩

private theorem diagonal {r : ℝ} (hr : 0 ≤ r) {x : V} (h : ‖x‖^2 = 2) :
    ‖(r*Real.sqrt 2/2) • x‖ = r := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have z := (sq_eq_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _)).mp (h.trans e.symm)
  rw [norm_smul,z,Real.norm_of_nonneg (by positivity)]
  linear_combination (r/2)*e

/-- An explicit triple of moves, each on the boundary of its allowed ball. -/
theorem equal_arm_moves {u v : V} {r : ℝ} (hr : 0 ≤ r)
    (e : ‖u‖ = ‖v‖) (d : u-v ≠ 0) :
    ∃ i j k : V, ‖i‖ = r ∧ ‖j‖ = r ∧ ‖k‖ = r ∧
      ‖(u+j-i)+(v+k-i)‖ = ‖u+v‖ + 2*r + r*Real.sqrt 2 ∧
      ‖(u+j-i)-(v+k-i)‖ = |‖u-v‖ - r*Real.sqrt 2| := by
  obtain ⟨q,t,hq,ht,p,a,b⟩ := axes e d
  let i := (-r) • q
  let j := (r*Real.sqrt 2/2) • (q-t)
  let k := (r*Real.sqrt 2/2) • (q+t)
  refine ⟨i,j,k,?_,?_,?_,?_,?_⟩
  · rw [show i = (-r) • q by rfl,norm_smul,hq,norm_neg,Real.norm_of_nonneg hr,mul_one]
  · exact diagonal hr (by rw [norm_sub_sq_real,p,hq,ht]; norm_num)
  · exact diagonal hr (by rw [norm_add_sq_real,p,hq,ht]; norm_num)
  · have s : (u+j-i)+(v+k-i) = (‖u+v‖ + 2*r + r*Real.sqrt 2) • q := by
      rw [add_smul,add_smul,a]
      unfold i j k
      module
    rw [s,norm_smul,Real.norm_of_nonneg (by positivity),hq,mul_one]
  · have s : (u+j-i)-(v+k-i) = (‖u-v‖ - r*Real.sqrt 2) • t := by
      rw [sub_smul,b]
      unfold i j k
      module
    rw [s,norm_smul,Real.norm_eq_abs,ht,mul_one]

theorem stable_iff_gap {u v : V} {r : ℝ} (hr : 0 ≤ r) (e : ‖u‖ = ‖v‖) :
    Stable u v r ↔ ‖u+v‖ + r*rate < ‖u-v‖ := by
  refine ⟨fun h => ?_,fun g => (cert_of_gap hr g).stable⟩
  have d : u-v ≠ 0 := by
    have z : ‖(0:V)‖ ≤ r := by simpa using hr
    have g := (negative_iff _ _).mpr (h 0 0 0 z z z)
    intro bad
    simp only [add_zero,sub_zero,bad,norm_zero] at g
    linarith only [g,norm_nonneg (u+v)]
  obtain ⟨i,j,k,hi,hj,hk,a,b⟩ := equal_arm_moves hr e d
  have g := (negative_iff _ _).mpr (h i j k hi.le hj.le hk.le)
  rw [a,b] at g
  unfold rate
  rcases le_total 0 (‖u-v‖ - r*Real.sqrt 2) with p | p
  · rw [abs_of_nonneg p] at g
    linarith only [g]
  rw [abs_of_nonpos p] at g
  linarith only [g,hr,norm_nonneg (u+v),norm_nonneg (u-v)]

theorem certified_iff_stable {u v : V} {r : ℝ} (hr : 0 ≤ r) (e : ‖u‖ = ‖v‖) :
    Certified u v r ↔ Stable u v r :=
  ⟨Certified.stable,fun h => cert_of_gap hr ((stable_iff_gap hr e).mp h)⟩

assert_kernel_only equal_arm_moves
assert_kernel_only stable_iff_gap
assert_kernel_only certified_iff_stable
end
end TetraStereo.Combinatorics.Universal.Binary

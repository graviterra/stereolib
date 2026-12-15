import TetraStereo.Combinatorics.UniversalOrbitPuckerChart
import TetraStereo.Combinatorics.UniversalOrbitHingeFrame

/-!
# A moving boundary in a five-site ring

Use a half-angle parameter for each of the two free arms. For every
left input from 0 to 1/2 and closing squared length k in [1,2),
one negative right input strictly between −1 and 0 gives equality.
Every greater left input exceeds k at that same right input.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
open Set Hinge UniversalStereo
noncomputable section

def residual (k u v : ℝ) :=
  (8-k)*u^2*v^2 + (4-k)*(u^2+v^2) - 8*u*v - k

def sep (u v : ℝ) := spanSq (hinge (u,v))

theorem unit_quadratic (u v : ℝ) :
    residual 1 u v = (7*u^2+3)*v^2 - 8*u*v + 3*u^2 - 1 := by
  unfold residual
  ring

theorem exact_level (k u v : ℝ) :
    residual k u v = 0 ↔ hinge (u,v) ∈ level k := by
  rw [hinge_iff]
  simp only [curve,mem_setOf,quart,quad,residual]
  constructor <;> intro h <;> linarith only [h]

theorem exact_sep (k u v : ℝ) : residual k u v = 0 ↔ sep u v = k := by
  rw [exact_level]
  simp [level,sep,hinge,arm_unit]

theorem cleared (k u v : ℝ) :
    residual k u v = (1+u^2)*(1+v^2)*(sep u v - k) := by
  have h := (exact_sep (sep u v) u v).mpr rfl
  unfold residual at h ⊢
  linarith only [h]

theorem signs (k u v : ℝ) :
    (residual k u v ≤ 0 ↔ sep u v ≤ k) ∧
    (0 ≤ residual k u v ↔ k ≤ sep u v) := by
  have h : 0 < (1+u^2)*(1+v^2) := by positivity
  rw [cleared]
  constructor
  · simpa only [mul_zero,sub_nonpos] using
      (mul_le_mul_iff_right₀ h (b := sep u v-k) (c := 0))
  simpa only [mul_zero,sub_nonneg] using
    (mul_le_mul_iff_right₀ h (b := 0) (c := sep u v-k))

def placement (u v : ℝ) :=
  pose (arm u).1 (arm v).1 (arm v).2 (arm u).2

theorem exact_ring (u v : ℝ) :
    residual 1 u v = 0 ↔ Realizes constraints (placement u v) := by
  constructor
  · intro h
    exact realize ((exact_level 1 u v).mp h)
  intro h
  obtain ⟨_,_,_,tu,_⟩ := (equations _).mp h
  rw [exact_sep]
  simp only [sep,spanSq,hinge]
  simp [placement,pose,normXYZ] at tu
  linarith only [tu]

variable {k u v w z : ℝ}

theorem root (lo : 1 ≤ k) (hi : k < 2) (hu : u ∈ Icc (0:ℝ) (1/2)) :
    ∃ v ∈ Ioo (-1:ℝ) 0, residual k u v = 0 := by
  have a : residual k u 0 < 0 := by
    unfold residual
    have sq := pow_le_pow_left₀ hu.1 hu.2 2
    linarith only [sq,lo,mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg u)]
  have b : 0 < residual k u (-1) := by
    unfold residual
    linarith only [hu.1,hi,mul_nonneg (sub_nonneg.mpr hi.le) (sq_nonneg u),sq_nonneg u]
  have c : Continuous (residual k u) := by unfold residual; fun_prop
  exact intermediate_value_Ioo' (by norm_num : (-1:ℝ) ≤ 0) c.continuousOn ⟨a,b⟩

theorem increasing (hi : k < 2) (hu : 0 ≤ u) (hz : u < z) (hv : v < 0) :
    residual k u v < residual k z v := by
  have pos : 0 < (8-k)*v^2 + (4-k) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith only [hi]) (sq_nonneg _))
      (by linarith only [hi])
  have h : 0 < ((8-k)*v^2+(4-k))*(z+u) - 8*v :=
    sub_pos.mpr (lt_trans (by linarith only [hv] : 8*v < 0)
      (mul_pos pos (by linarith only [hu,hz])))
  unfold residual
  linarith only [mul_pos (sub_pos.mpr hz) h]

theorem decreasing (hi : k < 2) (hu : 0 ≤ u) (hw : w < v) (hv : v < 0) :
    residual k u v < residual k u w := by
  have pos : 0 < (8-k)*u^2 + (4-k) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith only [hi]) (sq_nonneg _))
      (by linarith only [hi])
  have h := mul_neg_of_pos_of_neg pos (by linarith only [hw,hv] : w+v < 0)
  unfold residual
  linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hw)
    (by linarith only [h,hu] : ((8-k)*u^2+(4-k))*(w+v) - 8*u < 0)]

theorem root_unique (lo : 1 ≤ k) (hi : k < 2) (hu : u ∈ Icc (0:ℝ) (1/2)) :
    ∃! v, v ∈ Ioo (-1:ℝ) 0 ∧ residual k u v = 0 := by
  obtain ⟨v,s,r⟩ := root lo hi hu
  refine ⟨v,⟨s,r⟩,fun w p => ?_⟩
  rcases lt_trichotomy w v with l|e|l
  · exact ((decreasing hi hu.1 l s.2).ne (r.trans p.2.symm)).elim
  · exact e
  exact ((decreasing hi hu.1 l p.1.2).ne (p.2.trans r.symm)).elim

assert_kernel_only unit_quadratic
assert_kernel_only exact_level
assert_kernel_only exact_sep
assert_kernel_only cleared
assert_kernel_only signs
assert_kernel_only exact_ring
assert_kernel_only root
assert_kernel_only increasing
assert_kernel_only decreasing
assert_kernel_only root_unique
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon

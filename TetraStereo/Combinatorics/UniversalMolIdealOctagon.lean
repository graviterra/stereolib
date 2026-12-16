import TetraStereo.Combinatorics.UniversalMolIdealFrame
import TetraStereo.Combinatorics.UniversalShapeRigid

/-!
# The closed all-Z octagon has a unique single-bond Gram matrix

The four double-bond directions are sums of neighboring single-bond
directions. Their lengths and the two 120 degree angles at each axis
therefore follow from the entries of one Gram matrix. Its two remaining
entries are forced by closure. The explicit realization is nonplanar.
An orthogonal map relates any two direction frames, allowing reflection.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Octagon
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def scale : ℝ := Real.sqrt (1/2)

theorem scale_pos : 0 < scale := Real.sqrt_pos.mpr (by norm_num)

theorem scale_sq : scale ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)

def single : Fin 4 → V :=
  ![!₂[scale,scale,0],!₂[-scale,0,scale],!₂[scale,-scale,0],!₂[-scale,0,-scale]]

def axis (i : Fin 4) : V := single i + single (i+1)

theorem single_unit (i : Fin 4) : ‖single i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  fin_cases i <;> simp [single,Fin.sum_univ_succ] <;> nlinarith [scale_sq]

theorem adjacent (i : Fin 4) : ⟪single i,single (i+1)⟫_ℝ = -1/2 := by
  fin_cases i <;> simp [single,PiLp.inner_apply,Fin.sum_univ_succ] <;> nlinarith [scale_sq]

theorem sum_zero : (∑ i, single i) = 0 := by
  ext i
  fin_cases i <;> simp [single,Fin.sum_univ_succ]

theorem double_unit (i : Fin 4) : ‖axis i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [axis,norm_add_sq_real,single_unit,single_unit,adjacent]
  norm_num

theorem frame (i : Fin 4) : Frame .Z (single i) (axis i) (single (i+1)) := by
  rw [frameZ]
  simp only [UnitDir,real_inner_self_eq_norm_sq,single_unit,adjacent,axis]
  norm_num

theorem angles (i : Fin 4) :
    ⟪-single i,axis i⟫_ℝ = -1/2 ∧ ⟪-axis i,single (i+1)⟫_ℝ = -1/2 := by
  simp only [axis,inner_neg_left,inner_add_left,inner_add_right,
    real_inner_self_eq_norm_sq,single_unit,adjacent]
  norm_num

variable {f : Fin 4 → V}

theorem across (unit : ∀ i, ‖f i‖ = 1) (adj : ∀ i, ⟪f i,f (i+1)⟫_ℝ = -1/2)
    (close : (∑ i, f i) = 0) (i : Fin 4) : ⟪f i,f (i+2)⟫_ℝ = 0 := by
  have e : f i + (f (i+1) + (f (i+2) + f (i+3))) = 0 := by
    simpa [Fin.sum_univ_succ] using (Equiv.sum_comp (Equiv.addLeft i) f).trans close
  have t := congrArg (fun x : V => ⟪f i,x⟫_ℝ) e
  have prev : ⟪f i,f (i+3)⟫_ℝ = -1/2 := by
    rw [real_inner_comm]
    simpa only [(show ∀ k : Fin 4, k+3+1 = k by decide) i] using adj (i+3)
  simp only [inner_add_right,inner_zero_right,real_inner_self_eq_norm_sq,unit,prev,adj] at t
  linarith

theorem gram (unit : ∀ i, ‖f i‖ = 1) (adj : ∀ i, ⟪f i,f (i+1)⟫_ℝ = -1/2)
    (close : (∑ i, f i) = 0) (i j : Fin 4) :
    ⟪f i,f j⟫_ℝ = ⟪single i,single j⟫_ℝ := by
  have cases4 : ∀ i j : Fin 4, j = i ∨ j = i+1 ∨ j = i+2 ∨ i = j+1 := by decide
  rcases cases4 i j with rfl|rfl|rfl|rfl
  · rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,unit,single_unit]
  · rw [adj,adjacent]
  · rw [across unit adj close,across single_unit adjacent sum_zero]
  · rw [real_inner_comm (f j),real_inner_comm (single j),adj,adjacent]

/-- A full-rank certificate. Coplanar directional models cannot close. -/
theorem volume (unit : ∀ i, ‖f i‖ = 1) (adj : ∀ i, ⟪f i,f (i+1)⟫_ℝ = -1/2)
    (close : (∑ i, f i) = 0) :
    det (f 0) (f 1) (f 2) ^ 2 = 1/2 := by
  have a : ⟪f 0,f 1⟫_ℝ = -1/2 := adj 0
  have b : ⟪f 1,f 2⟫_ℝ = -1/2 := adj 1
  have c : ⟪f 0,f 2⟫_ℝ = 0 := across unit adj close 0
  rw [sq,HexagonOrbit.mixed_gram]
  simp only [real_inner_self_eq_norm_sq,unit,real_inner_comm (f 0) (f 1),
    real_inner_comm (f 0) (f 2),real_inner_comm (f 1) (f 2),a,b,c]
  norm_num

theorem rigid (unit : ∀ i, ‖f i‖ = 1) (adj : ∀ i, ⟪f i,f (i+1)⟫_ℝ = -1/2)
    (close : (∑ i, f i) = 0) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, R (single i) = f i := by
  have ne : det (f 0) (f 1) (f 2) ≠ 0 := by
    intro e
    have t := volume unit adj close
    rw [e] at t
    norm_num at t
  have align (p : Fin 4 → V) (g : ∀ i j, ⟪f i,f j⟫_ℝ = ⟪p i,p j⟫_ℝ)
      (v : det (f 0) (f 1) (f 2) = det (p 0) (p 1) (p 2)) :
      ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, R (p i) = f i := by
    have d (i j k : Fin 4) : det (f i) (f j) (f k) = det (p i) (p j) (p k) := by
      apply mul_left_cancel₀ ne
      rw [HexagonOrbit.mixed_gram,v,HexagonOrbit.mixed_gram]
      simp only [g]
    obtain ⟨R,_,t⟩ := Shape.rigid p f (fun i j => (g i j).symm) (fun i j k => (d i j k).symm)
    exact ⟨R,t⟩
  have g := gram unit adj close
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      ((volume unit adj close).trans (volume single_unit adjacent sum_zero).symm) with a|a
  · exact align single g a
  obtain ⟨R,t⟩ := align (fun i => -single i) (by simp [g])
    (by rw [a]; simp [det]; ring)
  exact ⟨(LinearIsometryEquiv.neg ℝ).trans R,t⟩

assert_kernel_only single_unit
assert_kernel_only adjacent
assert_kernel_only sum_zero
assert_kernel_only double_unit
assert_kernel_only frame
assert_kernel_only angles
assert_kernel_only across
assert_kernel_only gram
assert_kernel_only volume
assert_kernel_only rigid

end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Octagon

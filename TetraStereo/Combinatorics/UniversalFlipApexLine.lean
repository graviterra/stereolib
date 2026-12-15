import TetraStereo.Combinatorics.UniversalFlipLiftFaceArea

/-!
# Avoiding an affine line within a prescribed plane

At a point where the chosen linear test vanishes, moving a little along
its normal preserves the plane and puts the point off the line. The
test normal can always be chosen in three dimensions, even for a
singular defining triangle.
-/

namespace TetraStereo.Combinatorics.Universal.Flip

open HexagonStrip UniversalStereo Submodule Set Filter Topology
open scoped InnerProductSpace

private theorem normal_pair (d z : V) : ∃ n : V, n ≠ 0 ∧ ⟪d,n⟫_ℝ = 0 ∧ ⟪z,n⟫_ℝ = 0 := by
  let pair : Bool → V := fun i => if i then d else z
  let U := span ℝ (range pair)
  have h : Uᗮ ≠ ⊥ := by
    rw [Ne,orthogonal_eq_bot_iff]
    intro e
    have le : Module.finrank ℝ U ≤ Fintype.card Bool := finrank_range_le_card pair
    rw [e,finrank_top] at le
    norm_num [V] at le
  obtain ⟨n,hn,ne⟩ := exists_mem_ne_zero_of_ne_bot h
  exact ⟨n,ne,hn d (subset_span ⟨true,rfl⟩),hn z (subset_span ⟨false,rfl⟩)⟩

private noncomputable def faceNormal (v w : V) : V :=
  !₂[v 1*w 2-v 2*w 1, v 2*w 0-v 0*w 2, v 0*w 1-v 1*w 0]

private theorem plane_eq (x u v w : V) :
    orient ![x,u,v,w] = ⟪faceNormal (v-u) (w-u),u-x⟫_ℝ := by
  change det (u-x) (v-x) (w-x) = _
  simp [det,faceNormal,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

private theorem residual_pos (d y n : V) (hd : d ≠ 0) (dn : ⟪d,n⟫_ℝ = 0)
    (yn : ⟪y,n⟫_ℝ ≠ 0) : 0 < ‖y‖^2 * ‖d‖^2 - ⟪y,d⟫_ℝ^2 := by
  let z := ‖d‖^2 • y - ⟪y,d⟫_ℝ • d
  have nz : z ≠ 0 := by
    intro e
    have bad : ⟪z,n⟫_ℝ = 0 := by rw [e,inner_zero_left]
    unfold z at bad
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      dn,mul_zero,sub_zero] at bad
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)) yn bad
  have id : ⟪z,z⟫_ℝ = ‖d‖^2 * (‖y‖^2 * ‖d‖^2 - ⟪y,d⟫_ℝ^2) := by
    simp only [z,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm y d]
    simp only [real_inner_self_eq_norm_sq]
    ring
  apply pos_of_mul_pos_right _ (sq_nonneg ‖d‖)
  rw [← id,real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz)

private theorem off_line (x a b n : V) (hne : a ≠ b)
    (dn : ⟪b-a,n⟫_ℝ = 0) (xn : ⟪a-x,n⟫_ℝ ≠ 0) : 0 < area ![x,a,b,a] := by
  have eq : area ![x,a,b,a] = ‖a-x‖^2 * ‖b-a‖^2 - ⟪a-x,b-a⟫_ℝ^2 := by
    change ‖a-x‖^2 * ‖b-x‖^2 - ⟪a-x,b-x⟫_ℝ^2 = _
    rw [show b-x = (a-x)+(b-a) by module,norm_add_sq_real,inner_add_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [eq]
  exact residual_pos _ _ n (sub_ne_zero.mpr hne.symm) dn xn

theorem avoid_line (x u v w a b : V) (hne : a ≠ b) (plane : orient ![x,u,v,w] = 0)
    {U : Set V} (near : U ∈ 𝓝 x) :
    ∃ y ∈ U, orient ![y,u,v,w] = 0 ∧ 0 < area ![y,a,b,a] := by
  obtain ⟨n,nz,dn,zn⟩ := normal_pair (b-a) (faceNormal (v-u) (w-u))
  by_cases eq : ⟪a-x,n⟫_ℝ = 0
  · have cont : Continuous (fun t : ℝ => x + t • n) := by fun_prop
    have limit : Tendsto (fun t : ℝ => x + t • n) (𝓝[>] 0) (𝓝 x) := by
      simpa using (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨t,ht,hy⟩ := (show (Ioi (0:ℝ) ∩ (fun t => x + t • n) ⁻¹' U).Nonempty from
      Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin (limit near)))
    refine ⟨x + t • n,hy,?_,off_line _ _ _ n hne dn ?_⟩
    · rw [plane_eq,← sub_sub,inner_sub_right,← plane_eq,plane,real_inner_smul_right,zn]
      ring
    · rw [← sub_sub,inner_sub_left,eq,real_inner_smul_left,real_inner_self_eq_norm_sq]
      exact sub_ne_zero.mpr (mul_pos ht (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz))).ne
  exact ⟨x,mem_of_mem_nhds near,plane,off_line _ _ _ n hne dn eq⟩

assert_kernel_only avoid_line

end TetraStereo.Combinatorics.Universal.Flip

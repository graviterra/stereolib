import TetraStereo.Combinatorics.UniversalPlaneData
import TetraStereo.Combinatorics.UniversalPlaneGeometryBasis

/-!
# Canonical orientation-preserving placement from three measured rows

For a nondegenerate base, projecting onto the first two axes recovers
two coordinates and the squared height. The sign of the oriented volume
selects the actual height, with a false bit at zero. Thus the candidate
set includes a proper-motion copy of every real pose consistent with
the three rows. No unmeasured distance or injectivity assumption enters
the construction.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
open HexagonStrip HexagonCage
open scoped InnerProductSpace

variable {I : Type} (F : Frame I) {p : I → V}

noncomputable def signs (p : I → V) (i : I) : Bool :=
  decide (0 < volumeAt F.a p F.b F.c i)

theorem dot_real (rows : F.Reads p) (j : I) (hj : j ∈ [F.a,F.b,F.c]) (i : I) :
    ⟪p j-p F.a,p i-p F.a⟫_ℝ = (F.dot j i : ℝ) := by
  have d := norm_sub_sq_real (p j-p F.a) (p i-p F.a)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (p j) (p i),rows j hj,
    rows F.a List.mem_cons_self,rows F.a List.mem_cons_self] at d
  unfold dot
  push_cast
  linarith only [d]

private theorem x_dot (hu : 0 < F.u) (i : I) : F.dot F.b i = F.x i * F.u :=
  (div_mul_cancel₀ _ hu.ne').symm

private theorem y_dot (hw : 0 < F.w) (i : I) :
    F.dot F.c i = F.u * F.x F.c * F.x i + F.y i * F.w := by
  rw [y,div_mul_cancel₀ _ hw.ne',add_sub_cancel]

theorem normalize_proper (hu : 0 < F.u) (hw : 0 < F.w) (rows : F.Reads p) :
    (∀ i, 0 ≤ F.h i) ∧ Proper p (F.pose (F.signs p)) := by
  let U := Real.sqrt F.u
  let W := Real.sqrt F.w
  let s := (F.x F.c:ℝ)
  have up : 0 < (F.u:ℝ) := Rat.cast_pos.mpr hu
  have wp : 0 < (F.w:ℝ) := Rat.cast_pos.mpr hw
  have pu : 0 < U := Real.sqrt_pos.mpr up
  have pw : 0 < W := Real.sqrt_pos.mpr wp
  have uu : U^2 = F.u := Real.sq_sqrt up.le
  have ww : W^2 = F.w := Real.sq_sqrt wp.le
  have bv (i) : ⟪p F.b-p F.a,p i-p F.a⟫_ℝ = (F.x i:ℝ)*U^2 := by
    rw [F.dot_real rows F.b (by simp),F.x_dot hu,Rat.cast_mul,uu]
  have cv (i) : ⟪p F.c-p F.a,p i-p F.a⟫_ℝ = s*(F.x i:ℝ)*U^2 + (F.y i:ℝ)*W^2 := by
    rw [F.dot_real rows F.c (by simp),F.y_dot hw,uu,ww]
    push_cast
    unfold s
    ring
  have len (i) : ‖p i-p F.a‖^2 = (F.x i:ℝ)^2*U^2 + (F.y i:ℝ)^2*W^2 + (F.h i:ℝ) := by
    rw [rows F.a List.mem_cons_self,uu,ww,h]
    push_cast
    ring
  have bb : ‖p F.b-p F.a‖^2 = U^2 := (rows F.a List.mem_cons_self F.b).trans uu.symm
  have cc : ‖p F.c-p F.a‖^2 = s^2*U^2 + W^2 := by
    rw [rows F.a List.mem_cons_self,uu,ww,w]
    push_cast
    unfold s
    ring
  obtain ⟨R,d,rb,rc⟩ := align bb (bv F.c) cc
  have co (i) := coordinates pu pw rb rc (bv i) (cv i) (len i)
  constructor
  · intro i
    exact Rat.cast_nonneg (K := ℝ) |>.mp ((co i).2.2 ▸ sq_nonneg _)
  refine ⟨R,-R (p F.a),d,fun i => ?_⟩
  rw [← sub_eq_add_neg,← map_sub]
  let z := R (p i-p F.a) 2
  have vol : volumeAt F.a p F.b F.c i = U*W*z := by
    rw [volumeAt,← d,rb,rc]
    simp [det,z]
    ring
  have hz : (if F.signs p i then Real.sqrt (F.h i) else -Real.sqrt (F.h i)) = z := by
    have eq : z^2 = F.h i := (co i).2.2
    simp only [← eq,Real.sqrt_sq_eq_abs,signs,decide_eq_true_eq,vol,
      mul_pos_iff_of_pos_left (mul_pos pu pw)]
    split
    · exact abs_of_pos (by assumption)
    next neg => rw [abs_of_nonpos (le_of_not_gt neg),neg_neg]
  ext j
  fin_cases j
  · exact (co i).1
  · exact (co i).2.1
  exact hz.symm

theorem normalize (hu : 0 < F.u) (hw : 0 < F.w) (rows : F.Reads p) :
    ∃ f : I → Bool, (∀ i j, ‖F.pose f i-F.pose f j‖^2 = ‖p i-p j‖^2) ∧
      (∀ c : Constraint I, c.Holds p → c.Holds (F.pose f)) := by
  have m := (F.normalize_proper hu hw rows).2
  exact ⟨F.signs p,fun i j => (proper_distances m i j).symm,fun c => (proper_requests m c).mp⟩

assert_kernel_only dot_real
assert_kernel_only normalize_proper
assert_kernel_only normalize
end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame

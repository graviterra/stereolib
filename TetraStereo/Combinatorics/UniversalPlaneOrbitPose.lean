import TetraStereo.Combinatorics.UniversalPlaneGeometry
import TetraStereo.Combinatorics.UniversalPlanePair

/-!
# Anchor values and orientation signs of normalized poses

Only the three measured rows are fixed. A reference realization ensures
their mutual consistency. Every independent height choice preserves the
rows, though some choices may identify two labels.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame

open HexagonStrip HexagonCage
variable {I : Type} (F : Frame I)

abbrev Realization := {p : I → V // F.Reads p ∧ Function.Injective p}

theorem signs_proper {p q : I → V} (m : Proper p q) : F.signs p = F.signs q := by
  funext i
  simp only [signs,((sameShape_iff F.a p q).mpr m).2]

variable (hu : 0 < F.u) (hw : 0 < F.w) (r : F.Realization)

include hu hw r

private theorem base_values :
    F.x F.a = 0 ∧ F.x F.b = 1 ∧ F.y F.a = 0 ∧ F.y F.b = 0 ∧ F.y F.c = 1 ∧
    F.h F.a = 0 ∧ F.h F.b = 0 ∧ F.h F.c = 0 := by
  have diag (i) (hi : i ∈ [F.a,F.b,F.c]) : F.D i i = 0 := by
    have z := r.property.1 i hi i
    simpa using z.symm
  have sym (i) (hi : i ∈ [F.a,F.b,F.c]) (j) (hj : j ∈ [F.a,F.b,F.c]) :
      F.D i j = F.D j i := by
    apply Rat.cast_injective (α := ℝ)
    rw [← r.property.1 i hi,← r.property.1 j hj,norm_sub_rev]
  have da := diag F.a (by simp)
  have db := diag F.b (by simp)
  have dc := diag F.c (by simp)
  have ab := sym F.b (by simp) F.a (by simp)
  have ac := sym F.c (by simp) F.a (by simp)
  have bc := sym F.c (by simp) F.b (by simp)
  have xa : F.x F.a = 0 := by simp [x,dot,da,ab]
  have xb : F.x F.b = 1 := by
    have e : F.dot F.b F.b = F.u := by rw [dot,db,u]; ring
    rw [x,e,div_self hu.ne']
  have ya : F.y F.a = 0 := by simp [y,xa,dot,da,ac]
  have yb : F.y F.b = 0 := by
    have e : F.dot F.c F.b = F.dot F.b F.c := by rw [dot,dot,bc]; ring
    rw [y,e,xb,mul_one,x,mul_div_cancel₀ _ hu.ne',sub_self,zero_div]
  have yc : F.y F.c = 1 := by
    have e : F.dot F.c F.c = F.D F.a F.c := by rw [dot,dc]; ring
    rw [y,e,mul_assoc,← sq]
    exact div_self hw.ne'
  refine ⟨xa,xb,ya,yb,yc,?_,?_,?_⟩
  · simp [h,xa,ya,da]
  · simp [h,xb,yb,u]
  simp [h,yc,w]

theorem pose_anchors (f : I → Bool) :
    F.pose f F.a = 0 ∧ F.pose f F.b = !₂[Real.sqrt F.u,0,0] ∧
    F.pose f F.c = !₂[(F.x F.c:ℝ)*Real.sqrt F.u, Real.sqrt F.w,0] := by
  obtain ⟨xa,xb,ya,yb,yc,ha,hb,hc⟩ := F.base_values hu hw r
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    simp [pose,xa,xb,ya,yb,yc,ha,hb,hc]

theorem pose_volume (f : I → Bool) (i : I) :
    volumeAt F.a (F.pose f) F.b F.c i =
      Real.sqrt F.u * Real.sqrt F.w *
        (if f i then Real.sqrt (F.h i) else -Real.sqrt (F.h i)) := by
  obtain ⟨a,b,c⟩ := F.pose_anchors hu hw r f
  rw [volumeAt,a,b,c,sub_zero,sub_zero,sub_zero]
  simp [det,pose]
  ring_nf

theorem pose_signs (f : I → Bool) (i : I) :
    F.signs (F.pose f) i = if 0 < F.h i then f i else false := by
  have up : 0 < Real.sqrt (F.u:ℝ) := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hu)
  have wp : 0 < Real.sqrt (F.w:ℝ) := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)
  rw [signs,F.pose_volume hu hw r]
  cases f i
  · simp; positivity
  simp [mul_pos_iff_of_pos_left (mul_pos up wp),Real.sqrt_pos]

theorem pose_reads (f : I → Bool) : F.Reads (F.pose f) := by
  have h := (F.normalize_proper hu hw r.property.1).2
  obtain ⟨_,_,_,_,_,ha,hb,hc⟩ := F.base_values hu hw r
  intro j hj i
  have z : F.h j = 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  have rad : F.pairRad i j = 0 := by simp [pairRad,z]
  rw [← r.property.1 j hj,proper_distances h,F.pair_dist,F.pair_dist]
  simp [rad]

assert_kernel_only signs_proper
assert_kernel_only pose_anchors
assert_kernel_only pose_volume
assert_kernel_only pose_signs
assert_kernel_only pose_reads
end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame

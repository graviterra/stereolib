import TetraStereo.Combinatorics.UniversalPlaneOrbitPose
import Mathlib.SetTheory.Cardinal.Finite

/-!
# One bit per distinct nonflat profile

A profile consists of the two projection coefficients and the squared
height. In an injective realization, a fixed profile contains at most
two labels. If there are two, one must be above and one below the plane.
Switching a whole profile preserves injectivity and every measured row.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
open HexagonStrip HexagonCage

variable {I : Type} (F : Frame I)

def profile (i : I) : ℚ × ℚ × ℚ := (F.x i,F.y i,F.h i)

abbrev Profile := ↥(Set.range fun i : {i : I // 0 < F.h i} => F.profile i.val)

def slot (i : I) (hi : 0 < F.h i) : F.Profile := ⟨_,⟨i,hi⟩,rfl⟩

noncomputable def shifted (r : F.Realization) (g : F.Profile → Bool) (i : I) :=
  if hi : 0 < F.h i then F.signs r.val i ^^ g (F.slot i hi) else false

theorem same_pose {i j : I} {f : I → Bool}
    (eq : F.profile i = F.profile j) (same : f i = f j) :
    F.pose f i = F.pose f j := by
  simp only [profile,Prod.mk.injEq] at eq
  simp only [pose,eq.1,eq.2.1,eq.2.2,same]

private theorem height_sq (i : I) (hi : 0 ≤ F.h i) (f : I → Bool) :
    (F.pose f i 2)^2 = (F.h i:ℝ) := by
  change (if f i then Real.sqrt (F.h i:ℝ) else -Real.sqrt (F.h i:ℝ))^2 = _
  split <;> simp only [neg_sq,Real.sq_sqrt (Rat.cast_nonneg.mpr hi)]

private theorem cancel_shift (a b t : Bool) (e : (a ^^ t) = (b ^^ t)) : a = b :=
  by decide +revert

variable (hu : 0 < F.u) (hw : 0 < F.w) (r : F.Realization)
include hu hw r

theorem pose_profile (f : I → Bool) {i j : I} (eq : F.pose f i = F.pose f j) :
    F.profile i = F.profile j := by
  have nonneg := (F.normalize_proper hu hw r.property.1).1
  have xeq : (F.x i:ℝ) * Real.sqrt F.u = (F.x j:ℝ) * Real.sqrt F.u :=
    congrArg (fun v : V => v 0) eq
  have yeq : (F.y i:ℝ) * Real.sqrt F.w = (F.y j:ℝ) * Real.sqrt F.w :=
    congrArg (fun v : V => v 1) eq
  have hx := mul_right_cancel₀ (Real.sqrt_ne_zero'.mpr (Rat.cast_pos.mpr hu)) xeq
  have hy := mul_right_cancel₀ (Real.sqrt_ne_zero'.mpr (Rat.cast_pos.mpr hw)) yeq
  have hh : (F.h i:ℝ) = (F.h j:ℝ) := by
    rw [← F.height_sq i (nonneg i) f,← F.height_sq j (nonneg j) f,eq]
  simp only [profile,Prod.mk.injEq]
  exact ⟨Rat.cast_injective hx,Rat.cast_injective hy,Rat.cast_injective hh⟩

theorem sign_flat (i : I) (flat : ¬ 0 < F.h i) : F.signs r.val i = false := by
  have eq := F.signs_proper (F.normalize_proper hu hw r.property.1).2
  exact (congrFun eq i).trans ((F.pose_signs hu hw r _ i).trans (if_neg flat))

theorem profile_sign {i j : I} (eq : F.profile i = F.profile j) :
    F.signs r.val i = F.signs r.val j ↔ i = j := by
  have inj := (proper_injective (F.normalize_proper hu hw r.property.1).2).mp r.property.2
  exact ⟨fun same => inj (F.same_pose eq same), fun same => congrArg _ same⟩

theorem multiplicity (v : ℚ × ℚ × ℚ) :
    Nat.card {i : I // F.profile i = v} ≤ 2 := by
  have inj : Function.Injective (fun i : {i : I // F.profile i = v} => F.signs r.val i.val) :=
    fun i j eq => Subtype.ext ((F.profile_sign hu hw r (i.property.trans j.property.symm)).mp eq)
  simpa using Nat.card_le_card_of_injective _ inj

theorem shifted_injective (g : F.Profile → Bool) :
    Function.Injective (F.pose (F.shifted r g)) := by
  intro i j e
  have eq := F.pose_profile hu hw r _ e
  have hh : F.h i = F.h j := congrArg (fun t => t.2.2) eq
  apply (F.profile_sign hu hw r eq).mp
  by_cases a : 0 < F.h i
  · have b := a.trans_eq hh
    have slots : F.slot i a = F.slot j b := Subtype.ext eq
    have same : F.signs (F.pose (F.shifted r g)) i = F.signs (F.pose (F.shifted r g)) j := by
      simp only [signs,volumeAt,e]
    rw [F.pose_signs hu hw r,F.pose_signs hu hw r,if_pos a,if_pos b] at same
    simp only [shifted,dif_pos a,dif_pos b,slots] at same
    exact cancel_shift _ _ _ same
  rw [F.sign_flat hu hw r i a,F.sign_flat hu hw r j (hh ▸ a)]

noncomputable def shiftedPose (g : F.Profile → Bool) : F.Realization :=
  ⟨F.pose (F.shifted r g),F.pose_reads hu hw r _,F.shifted_injective hu hw r g⟩

theorem shiftedPose_signs (g : F.Profile → Bool) :
    F.signs (F.shiftedPose hu hw r g).val = F.shifted r g := by
  funext i
  change F.signs (F.pose _) i = _
  rw [F.pose_signs hu hw r]
  by_cases a : 0 < F.h i
  · rw [if_pos a]
  simp only [if_neg a,shifted,dif_neg a]

assert_kernel_only pose_profile
assert_kernel_only sign_flat
assert_kernel_only profile_sign
assert_kernel_only multiplicity
assert_kernel_only shifted_injective
assert_kernel_only shiftedPose_signs
end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame

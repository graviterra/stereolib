import TetraStereo.Combinatorics.UniversalMolClarParityDensity
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Avoiding a collapsed face

If all measurements on one face occur already on its intersection
with another face, the cone of forbidden directions is the image
of a lower dimensional C¹ map.
-/
namespace TetraStereo.Clar.Parity
open Metric Filter Module
open scoped Classical Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {k h j : ι} {F : Space ι → Space ι}

abbrev Drop (k : ι) := {i : ι // i ≠ k}

def crush (k h : ι) (v : Space (Drop k)) : Space ι :=
  fun i => if e : i ≠ k then if i = h then 0 else v ⟨i,e⟩ else 0

theorem crush_smooth (k h : ι) : ContDiff ℝ 1 (crush k h) := by
  refine contDiff_pi.mpr fun i => ?_
  by_cases e : i ≠ k
  · by_cases t : i = h
    · simp only [crush,dif_pos e,if_pos t]
      exact contDiff_const
    simp only [crush,dif_pos e,if_neg t]
    exact contDiff_apply ℝ ℝ _
  simp only [crush,dif_neg e]
  exact contDiff_const

omit [Fintype ι] in
theorem crush_lift (t : h ≠ k) {w : Space ι} (u : w k = 0) (v : w h = 0) (r : ℝ) :
    ∃ s : Space (Drop k), s ⟨h,t⟩ = r ∧ crush k h s = w := by
  refine ⟨fun i => if i.val = h then r else w i.val,if_pos rfl,?_⟩
  funext i
  by_cases e : i = k
  · subst i
    simp [crush,u]
  by_cases f : i = h
  · subst i
    simp [crush,v]
  simp [crush,e,f]

theorem avoid_direction (A : Space ι ≃L[ℝ] Space ι) (c : ContDiff ℝ 1 F) (t : h ≠ k)
    (turn : ∀ z, z k = 0 → ∃ w, w k = 0 ∧ w h = 0 ∧ F w = F z)
    (q : 0 < A (axis j) k) (y : Space ι) :
    ∃ s : Space ι, ‖s - axis j‖ < 1 / 8 ∧ 0 < A s k ∧
      ∀ z, z k = 0 → ∀ r : ℝ, r ≠ 0 → F y - F z ≠ r • A s := by
  let T (v : Space (Drop k)) := A.symm (v ⟨h,t⟩ • (F y - F (crush k h v)))
  have smooth : ContDiff ℝ 1 T := A.symm.contDiff.comp
    ((contDiff_apply ℝ ℝ ⟨h,t⟩).smul (contDiff_const.sub (c.comp (crush_smooth k h))))
  have small : finrank ℝ (Space (Drop k)) < finrank ℝ (Space ι) := by
    rw [finrank_pi,finrank_pi]
    exact Fintype.card_subtype_lt (x := k) (fun n => n rfl)
  have dense := dense_compl_of_dimH_lt_finrank
    (E := Space ι) (smooth.dimH_range_le.trans_lt (by exact_mod_cast small))
  let U : Set (Space ι) := {s | ‖s - axis j‖ < 1 / 8 ∧ 0 < A s k}
  have op : IsOpen U :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
      (isOpen_lt continuous_const ((continuous_apply k).comp A.continuous))
  have ne : U.Nonempty := ⟨axis j,by simp,q⟩
  obtain ⟨s,ns,n,p⟩ := dense.exists_mem_open op ne
  refine ⟨s,n,p,?_⟩
  intro z e r hr eq
  obtain ⟨w,a,b,f⟩ := turn _ e
  obtain ⟨v,l,m⟩ := crush_lift t a b r⁻¹
  apply ns
  refine ⟨v,?_⟩
  unfold T
  rw [l,m,f,eq,inv_smul_smul₀ hr,A.symm_apply_apply]

assert_kernel_only avoid_direction
end
end TetraStereo.Clar.Parity

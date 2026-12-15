import TetraStereo.Combinatorics.UniversalOrbitPuckerLift
import TetraStereo.Combinatorics.UniversalOrbitGeometrySignWalk

/-! # Two chiral paths and two comparisons give an odd cycle

The normalized half-angle directions are (0,1) → (1,0) → (0,−1).
At the middle direction the laboratory position is changed by translation.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
noncomputable section
open Set

open HexagonStrip HexagonCage UniversalStereo Mirror
open scoped unitInterval
namespace Cut

def leg (a : ℝ) (t : I) : Ray := (t.val,(1-2*a)*(1-t.val))

theorem leg_ne {a : ℝ} (ha : a = 0 ∨ a = 1) (t : I) : leg a t ≠ 0 := by
  intro e
  have h := congrArg Prod.fst e
  have k := congrArg Prod.snd e
  change t.val = 0 at h
  rcases ha with rfl|rfl <;> norm_num [leg,h] at k

theorem leg_mem {a : ℝ} (ha : a = 0 ∨ a = 1) (t : I) : lift a (leg a t) ∈ C := by
  apply lift_mem a (leg_ne ha _) t.property.1
  rcases ha with rfl|rfl
  · exact .inl ⟨rfl,by simpa [leg] using sub_nonneg.mpr t.property.2⟩
  exact .inr ⟨rfl,by simp [leg]; linarith [t.property.2]⟩

theorem leg_cont {a : ℝ} (ha : a = 0 ∨ a = 1) : Continuous (fun t => lift a (leg a t)) := by
  have c : Continuous (leg a) := by unfold leg; fun_prop
  have s := (stretch_cont (k := 1) (by norm_num) (by norm_num)).comp_continuous c (leg_ne ha)
  have u := place_cont.comp (continuous_hinge.comp s)
  exact continuous_pi fun i => ((continuous_apply i).comp u).add continuous_const

theorem along {a : ℝ} (ha : a = 0 ∨ a = 1) :
    JoinedIn C (lift a (0,1-2*a)) (lift a (1,0)) := by
  refine ⟨⟨⟨_,leg_cont ha⟩,?_,?_⟩,leg_mem ha⟩
  · change lift a (leg a 0) = _
    simp [leg]
  change lift a (leg a 1) = _
  simp [leg]

theorem legs : JoinedIn C (lift 0 (0,1)) (lift 0 (1,0)) ∧
    JoinedIn C (lift 1 (-(0,1))) (lift 1 (1,0)) := by
  constructor
  · simpa using along (a := 0) (Or.inl rfl)
  norm_num
  have e := along (a := 1) (Or.inr rfl)
  norm_num at e
  exact e

theorem loop : Walk labelled C (lift 0 (0,1)) false (lift 0 (0,1)) true := by
  obtain ⟨p,q⟩ := legs
  have e := same_class 0 1 (1,0)
  have h := opposite_class 1 0 (0,1)
  exact (Walk.path p).trans ((Walk.direct p.target_mem q.target_mem e).trans
    ((Walk.path q.symm).trans (Walk.mirror (b := true) p.source_mem q.source_mem h).symm))

theorem missed_by_paths : occurs allSites labelled window .bypass = false ∧
    solve allSites labelled window = none ∧
    ¬ ∃ f, Pseudoscalar labelled C f ∧ ∀ x ∈ C, f x ≠ 0 := by
  have h := (odd_cycle_iff sites_full labelled window).mpr ⟨_,loop⟩
  refine ⟨no_bypass,h,fun e => ?_⟩
  have t := (solve_iff sites_full labelled window).mpr e
  rw [h] at t
  exact Bool.false_ne_true t

assert_kernel_only leg_ne
assert_kernel_only leg_mem
assert_kernel_only leg_cont
assert_kernel_only along
assert_kernel_only legs
assert_kernel_only loop
assert_kernel_only missed_by_paths
end Cut
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge

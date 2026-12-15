import TetraStereo.Combinatorics.UniversalBinaryHullBase
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# A strictly obtuse family with a spare vector lies in one exposed plane

Project zero onto the convex hull. Every vertex is on the supporting
plane, as a vertex strictly above the plane would separate the projection
from the whole hull. A further vector strictly obtuse to this family is
on the opposite side of the parallel plane through zero.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonStrip Packing
open scoped InnerProductSpace

private theorem hull_below {s : Set V} {d y : V} {c : ℝ}
    (hy : y ∈ convexHull ℝ s) (lt : ∀ v ∈ s, ⟪d,v⟫_ℝ < c) : ⟪d,y⟫_ℝ < c := by
  have hc : Convex ℝ {x : V | ⟪d,x⟫_ℝ < c} := convex_halfSpace_lt
    (f:=fun x : V => ⟪d,x⟫_ℝ)
    ⟨fun _ _ => inner_add_right _ _ _,fun _ _ => real_inner_smul_right _ _ _⟩ _
  exact convexHull_min (fun x hx => lt x hx) hc hy

theorem spare_plane {s : Set V} (fin : s.Finite) (ne : s.Nonempty) {k : V}
    (ob : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ⟪u,v⟫_ℝ < 0)
    (hk : ∀ v ∈ s, ⟪k,v⟫_ℝ < 0) :
    ∃ d : V, ⟪d,k⟫_ℝ < 0 ∧ ∀ v ∈ s, ⟪d,v⟫_ℝ = ⟪d,d⟫_ℝ := by
  have cv := convex_convexHull ℝ s
  obtain ⟨d,hd,minimum⟩ := exists_norm_eq_iInf_of_complete_convex
    (ne.mono (subset_convexHull ℝ s)) fin.isCompact_convexHull.isClosed.isComplete cv (0 : V)
  refine ⟨d,by rw [real_inner_comm]; exact hull_below hd hk,?_⟩
  have bound (v : V) (hv : v ∈ s) : ⟪d,d⟫_ℝ ≤ ⟪d,v⟫_ℝ := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero cv hd).mp minimum v
      (subset_convexHull ℝ s hv)
    rw [zero_sub,inner_neg_left,inner_sub_right] at h
    linarith
  intro v hv
  apply le_antisymm _ (bound v hv)
  by_contra! strict
  obtain ⟨t,ht,large⟩ : ∃ t : ℝ, 0 ≤ t ∧
      ⟪v,v⟫_ℝ < t * (⟪d,v⟫_ℝ - ⟪d,d⟫_ℝ) := by
    obtain ⟨t, ht⟩ := exists_gt (max 0 (⟪v,v⟫_ℝ / (⟪d,v⟫_ℝ - ⟪d,d⟫_ℝ)))
    exact ⟨t, (lt_of_le_of_lt (le_max_left ..) ht).le,
      (div_lt_iff₀ (sub_pos.mpr strict)).mp (lt_of_le_of_lt (le_max_right ..) ht)⟩
  have low : ⟪v-t • d,d⟫_ℝ < -t * ⟪d,d⟫_ℝ := by
    apply hull_below hd
    intro u hu
    rw [inner_sub_left,real_inner_smul_left]
    by_cases h : v = u
    · subst u
      linarith only [large]
    linarith only [ob v hv u hu h,mul_le_mul_of_nonneg_left (bound u hu) ht]
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm d v] at low
  linarith only [low,strict,real_inner_self_nonneg (x:=d)]

assert_kernel_only spare_plane
end TetraStereo.Combinatorics.Universal.Binary

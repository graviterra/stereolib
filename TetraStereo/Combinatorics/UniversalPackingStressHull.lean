import TetraStereo.Combinatorics.UniversalPackingStressMaximum
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Equality of the two force hulls

The convex hull of all endpoints carrying nonzero loads is exactly
the convex hull of sites with nonzero resultant force. The signed
load magnitudes need not agree at the two ends of an edge.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

variable {I : Type} [Fintype I] {p : I → V} {w : I → I → ℝ}

theorem force_hull (hp : Function.Injective p)
    (loop : ∀ i, w i i = 0) (paired : ∀ i j, w i j ≠ 0 → w j i ≠ 0)
    (ha : ∀ i j k, w i j ≠ 0 → w i k ≠ 0 → j ≠ k → ⟪p j-p i,p k-p i⟫_ℝ ≤ 0) :
    convexHull ℝ (p '' {i | ∃ j, w i j ≠ 0}) =
      convexHull ℝ (p '' {i | (∑ j, w i j • (p j-p i)) ≠ 0}) := by
  let s := {i | (∑ j, w i j • (p j-p i)) ≠ 0}
  have closed : IsClosed (convexHull ℝ (p '' s)) :=
    ((Set.toFinite s).image p).isCompact_convexHull.isClosed
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (Set.image_mono ?_))
  · rintro _ ⟨i,⟨j,hj⟩,rfl⟩
    by_contra bad
    obtain ⟨f,b,low,high⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) closed bad
    obtain ⟨k,hk,top⟩ := force_maximum hp loop paired ha ⟨i,j,hj⟩ f.toLinearMap
    have below := low (p k) (subset_convexHull ℝ _ ⟨k,hk,rfl⟩)
    exact (below.trans high).not_ge (top i j hj)
  intro i hi
  change (∑ j, w i j • (p j-p i)) ≠ 0 at hi
  change ∃ j, w i j ≠ 0
  by_contra! zero
  exact hi (by simp [zero])

theorem Net.force_hull (G : Net I) (hp : Function.Injective p)
    (ha : G.Nonacute p) (w : I → I → ℝ)
    (sym : ∀ i j, w i j = w j i) (support : ∀ i j, w i j ≠ 0 → G.edge i j) :
    convexHull ℝ (p '' {i | ∃ j, w i j ≠ 0}) =
      convexHull ℝ (p '' {i | (∑ j, w i j • (p j-p i)) ≠ 0}) :=
  Packing.force_hull hp (fun i => by
    by_contra e
    exact G.loopless i (support i i e))
    (fun i j e => by rwa [sym j i])
    (fun i j k e f => ha i j k (support i j e) (support i k f))

assert_kernel_only force_hull
assert_kernel_only Net.force_hull
end TetraStereo.Combinatorics.Universal.Packing

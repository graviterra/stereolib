import TetraStereo.Combinatorics.UniversalPackingStressLocalPeak
import TetraStereo.Combinatorics.UniversalPackingStressLocalTilt
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# An exact local criterion for equality of the force hulls

Every symmetric load has equal endpoint and resultant hulls precisely
when all open-hemisphere stars are independent. A failed star supplies
an explicit counterexample using loads on just its incident edges.
The reverse implication holds even for unequal magnitudes at the
two ends, provided the support is symmetric.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

namespace Net
variable {I : Type} [Fintype I] {p : I → V} {G : Net I}

def AllForceHulls (G : Net I) (p : I → V) : Prop :=
  ∀ w : I → I → ℝ, (∀ i j, w i j = w j i) → (∀ i j, w i j ≠ 0 → G.edge i j) →
    convexHull ℝ (p '' {i | ∃ j, w i j ≠ 0}) =
      convexHull ℝ (p '' {i | (∑ j, w i j • (p j-p i)) ≠ 0})

theorem FreeStars.force_hull (h : G.FreeStars p) (hp : Function.Injective p)
    (w : I → I → ℝ) (paired : ∀ i j, w i j ≠ 0 → w j i ≠ 0)
    (support : ∀ i j, w i j ≠ 0 → G.edge i j) :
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
    obtain ⟨k,hk,top⟩ := h.maximum hp w paired support ⟨i,j,hj⟩
      ((InnerProductSpace.toDual ℝ V).symm f)
    have below := low (p k) (subset_convexHull ℝ _ ⟨k,hk,rfl⟩)
    have e := top i j hj
    rw [InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply] at e
    exact (below.trans high).not_ge e
  intro i hi
  change (∑ j, w i j • (p j-p i)) ≠ 0 at hi
  change ∃ j, w i j ≠ 0
  by_contra! zero
  exact hi (by simp [zero])

theorem AllForceHulls.freeStars (h : G.AllForceHulls p) : G.FreeStars p := by
  classical
  intro i d w star balance j
  by_contra e
  let load (a b : I) := if a = i then w b else if b = i then w a else 0
  have sym (a b : I) : load a b = load b a := by
    by_cases a' : a = i <;> by_cases b' : b = i <;> simp [load,a',b']
  have support (a b : I) (ne : load a b ≠ 0) : G.edge a b := by
    by_cases a' : a = i
    · subst a
      exact (star b (by simpa [load] using ne)).1
    by_cases b' : b = i
    · subst b
      exact G.symm (star a (by simpa [load,a'] using ne)).1
    exact (ne (by simp [load,a',b'])).elim
  have peak : p i ∈ convexHull ℝ (p '' {a | ∃ b, load a b ≠ 0}) :=
    subset_convexHull ℝ _ ⟨i,⟨j,by simpa [load] using e⟩,rfl⟩
  rw [h load sym support] at peak
  let cut := {x : V | ⟪d,x⟫_ℝ < ⟪d,p i⟫_ℝ}
  have hc : Convex ℝ cut := convex_halfSpace_lt (f:=fun x : V => ⟪d,x⟫_ℝ)
    ⟨fun _ _ => inner_add_right _ _ _,fun _ _ => real_inner_smul_right _ _ _⟩ _
  have below : (p '' {a | (∑ b, load a b • (p b-p a)) ≠ 0}) ⊆ cut := by
    rintro _ ⟨a,ha,rfl⟩
    change (∑ b, load a b • (p b-p a)) ≠ 0 at ha
    have ne : a ≠ i := by
      intro eq
      subst a
      exact ha (by simpa [load] using balance)
    have nz : w a ≠ 0 := by
      intro zero
      exact ha (by simp [load,ne,zero])
    have neg := (star a nz).2
    rw [inner_sub_right] at neg
    exact sub_neg.mp neg
  exact (lt_irrefl ⟪d,p i⟫_ℝ) (convexHull_min below hc peak)

theorem force_hull_iff (G : Net I) (hp : Function.Injective p) :
    G.AllForceHulls p ↔ G.FreeStars p :=
  ⟨AllForceHulls.freeStars,fun h w sym support =>
    h.force_hull hp w (fun i j e => by rwa [sym j i]) support⟩

assert_kernel_only FreeStars.force_hull
assert_kernel_only AllForceHulls.freeStars
assert_kernel_only force_hull_iff
end Net
end TetraStereo.Combinatorics.Universal.Packing

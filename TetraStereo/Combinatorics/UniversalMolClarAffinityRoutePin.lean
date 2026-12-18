import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteDeterminant

/-! # Coordinates in a plane containing the observed first pair -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

structure Aligned (j : Site) (B : Mask) (u : Rays) : Prop where
  eqs : Vanish {s₀,j} B u
  first : u s₀ = vx
  second : u j = vy
  plane : ∀ k, (u k).z = 0

theorem align (e : Vanish {s₀,j} B u) (g : Flat u) (t : s₀ ≠ j) :
    ∃ v, Aligned j B v := by
  obtain ⟨v,h,a,b,c⟩ := e.pair g (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) t
  exact ⟨v,h,a,b,c⟩

theorem Aligned.enters (e : Aligned j B u) (h : i ∈ B) (t : i ∉ ({s₀,j} : Mask)) :
    Batch.pure u {s₀,j} {i} = 0 :=
  e.eqs.middle (disjoint_singleton_right.mpr t) (singleton_subset_iff.mpr h)

theorem Aligned.together {k : Site} (e : Aligned j B u) (a : i ∈ B) (b : k ∈ B)
    (t : Disjoint ({s₀,j} : Mask) {i,k}) : Batch.pure u {s₀,j} {i,k} = 0 :=
  e.eqs.middle t (insert_subset_iff.mpr ⟨a,singleton_subset_iff.mpr b⟩)

def Pinned (v : Dir) (a b : ℝ) :=
  ∃ x : ℝ, (a^2+b^2)*x^2 = 1 ∧ v = pin a b 0 x 0

theorem Aligned.pinning {a b : ℝ} (e : Aligned j B u) (i) (ha : a ≠ 0)
    (t : a*(u i).x+b*(u i).y=0) : Pinned (u i) a b :=
  planar_pin ha (e.eqs.unit i) (e.plane i) t

theorem Aligned.live (e : Aligned j B u) (i) : nontrivial (u i).x (u i).y :=
  planar_nonzero (e.eqs.unit i) (e.plane i)

assert_kernel_only Aligned.pinning

end
end TetraStereo.Clar.Affinity.Route

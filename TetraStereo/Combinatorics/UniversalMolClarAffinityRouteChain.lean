import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteSeparate

/-! # Partial laws along a path of three nested measurement rounds -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

/-- The directions live in one plane, with arbitrary common orientation. -/
def Flat (u : Rays) := ∀ i j k, inner (normal (u i) (u j)) (u k) = 0

/-- Along any mutually orthogonal set, at most one overlap with a new
direction can be nonzero. In particular this holds for a Pauli triad. -/
def Grid (u : Rays) :=
  ∀ i j k, (1-inner (u i) (u j)^2) * inner (u i) (u k) * inner (u j) (u k) = 0

def Narrow (u : Rays) := Flat u ∨ Grid u

def PrefixMask (A B T : Mask) := T ⊆ A ∨ (A ⊆ T ∧ T ⊆ B) ∨ B ⊆ T

structure Vanish (A B : Mask) (u : Rays) : Prop where
  grow : A ⊆ B
  unit : ∀ i, inner (u i) (u i) = 1
  zero : ∀ T, PrefixMask A B T → probe u T = 0

theorem Vanish.same (e : Vanish A B u) (h : Batch.Same u v) : Vanish A B v :=
  ⟨e.grow,fun i => (h i i).symm.trans (e.unit i),
    fun T t => (probe_same h T).symm.trans (e.zero T t)⟩

theorem Vanish.shifted (e : Vanish A B u) : Vanish (shift A) (shift B) (u ∘ move) := by
  refine ⟨map_subset_map.mpr e.grow,fun i => e.unit _,fun T t => ?_⟩
  have q : PrefixMask A B (T.map move.toEmbedding) := by
    simpa only [PrefixMask,shift,subset_map_symm,map_symm_subset] using t
  have w := e.zero _ q
  rw [probe,←D_turn] at w
  simpa only [probe,Function.comp_def,mem_map_equiv,Equiv.symm_apply_apply] using w

theorem Vanish.first (e : Vanish A B u) : Separated u A :=
  fun _ a _ b p => detect p
    (e.zero _ (.inl (insert_subset_iff.mpr ⟨a,singleton_subset_iff.mpr b⟩)))

theorem Vanish.middle (e : Vanish A B u) (d : Disjoint A T) (t : T ⊆ B) :
    Batch.pure u A T = 0 :=
  extract _ _ _ d fun _ k => e.zero _ (.inr (.inl
    ⟨subset_union_left,union_subset e.grow (k.trans t)⟩))

theorem Vanish.last (e : Vanish A B u) (d : Disjoint B T) : Batch.pure u B T = 0 :=
  extract _ _ _ d fun _ _ => e.zero _ (.inr (.inr subset_union_left))

assert_kernel_only Vanish.middle
assert_kernel_only Vanish.last

end
end TetraStereo.Clar.Affinity.Route

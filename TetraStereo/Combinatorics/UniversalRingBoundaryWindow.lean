import TetraStereo.Combinatorics.UniversalRingBoundaryDensity
import TetraStereo.Combinatorics.UniversalRingBoundaryMetric

/-!
# When every nontrivial metric symmetry is an emergence

An open placement window allows a generic asymmetric perturbation.
This proves density in the space of realizable reports, even though
the latter can have empty interior in the space of numeric arrays.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit HexagonStrip Equiv Set

variable {I : Type} [Fintype I] (m : Marking I) (U : Set (I → V))

theorem dense_free (hn : 3 ≤ Fintype.card I) (hu : IsOpen U) :
    Dense {D : table '' U | ¬ Symmetric m D.val} := by
  intro D
  rw [closure_subtype]
  obtain ⟨p,hp,e⟩ := D.property
  rw [← e]
  apply mem_closure_iff.mpr
  intro W hw hw'
  obtain ⟨q,hq,hqu,hqw⟩ := (dense_asymmetric hn).exists_mem_open
    (hu.inter (hw.preimage continuous_table)) ⟨p,hp,hw'⟩
  refine ⟨table q,hqw,⟨table q,q,hqu,rfl⟩,?_,rfl⟩
  rintro ⟨g,_,ne,eq⟩
  exact ne (hq g eq)

variable [DecidableEq I]

theorem free_below (S : Set (Table I)) :
    {D : S | ¬ Symmetric m D.val} = below (fixes m S) 2 := by
  ext D
  have one : (1 : Perm I) ∈ fixes m S D :=
    (mem_fixes _ _ _ _).mpr ⟨Allowed.refl m,fun _ _ => rfl⟩
  change ¬ Symmetric m D.val ↔ (fixes m S D).card < 2
  constructor
  · intro no
    have sub : fixes m S D ⊆ {1} := by
      intro g hg
      obtain ⟨allowed,e⟩ := (mem_fixes _ _ _ _).mp hg
      exact Finset.mem_singleton.mpr (by_contra fun ne => no ⟨g,allowed,ne,e⟩)
    exact lt_of_le_of_lt (Finset.card_le_card sub) (by simp)
  · rintro few ⟨g,a,ne,h⟩
    have sub : ({1} : Finset (Perm I)) ⊂ fixes m S D :=
      ⟨Finset.singleton_subset_iff.mpr one,fun back =>
        ne (Finset.mem_singleton.mp (back ((mem_fixes _ _ _ _).mpr ⟨a,h⟩)))⟩
    have many := Finset.card_lt_card sub
    rw [Finset.card_singleton] at many
    omega

theorem free_frontier (hn : 3 ≤ Fintype.card I) (hu : IsOpen U) (D : table '' U) :
    D ∈ frontier {E : table '' U | ¬ Symmetric m E.val} ↔ Symmetric m D.val := by
  have op : IsOpen {E : table '' U | ¬ Symmetric m E.val} := by
    rw [free_below]
    exact below_open _ (closed_fixes m _) _
  rw [frontier,op.interior_eq, (dense_free m U hn hu).closure_eq]
  simp

omit [DecidableEq I] in
theorem emerges_in_window (hn : 3 ≤ Fintype.card I) (hu : IsOpen U) (D : table '' U) :
    Emerges m (table '' U) D ↔ Symmetric m D.val := by
  refine ⟨emerges_symmetric _ _ _,?_⟩
  rintro ⟨g,hg,ne,h⟩
  refine ⟨g,hg,h,closure_mono ?_ (dense_free m U hn hu D)⟩
  exact fun _ hx he => hx ⟨g,hg,ne,he⟩

theorem boundary_in_window (hn : 3 ≤ Fintype.card I) (hu : IsOpen U)
    {p : I → V} (hp : p ∈ U) :
    let S := table '' U
    let D : S := ⟨table p,p,hp,rfl⟩
    D ∈ frontier (below (fixes m S) (fixes m S D).card) ↔
      ∃ g : Perm I, Allowed m g ∧ g ≠ 1 ∧
        ∃ R : UniversalStereo.Path.Motion, ∀ i, R (p i) = p (g i) := by
  dsimp only
  rw [boundary_iff,emerges_in_window m U hn hu]
  exact symmetric_iff m p

assert_kernel_only dense_free
assert_kernel_only free_below
assert_kernel_only free_frontier
assert_kernel_only emerges_in_window
assert_kernel_only boundary_in_window

end TetraStereo.Combinatorics.RingBoundary

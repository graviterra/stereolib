import TetraStereo.Combinatorics.UniversalRingBoundaryOutput

/-!
# The topology of feasible unlabelled reports

When the feasible set is stable under the allowed relabellings, the image
of a relatively open set is relatively open in the measurement range.
The closed-map assumption concerns the ambient sensor. Feasibility need
not itself be an open or closed condition.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Set
noncomputable section

variable {I Y : Type}

def project (read : Table I → Y) (S : Set (Table I)) (D : S) : read '' S :=
  ⟨read D.val, D.val, D.property, rfl⟩

variable [TopologicalSpace Y] {read : Table I → Y}

theorem project_cont (S : Set (Table I)) (ct : Continuous read) :
    Continuous (project read S) :=
  (ct.comp continuous_subtype_val).subtype_mk _

theorem project_open (m : Marking I) (S : Set (Table I)) (h : Faithful m read)
    (cl : IsClosedMap read) (stable : Stable m S) : IsOpenMap (project read S) := by
  intro V hv
  obtain ⟨U, hu, rfl⟩ := isOpen_induced_iff.mp hv
  let A := {E : Table I | ∃ g, Allowed m g ∧ relabel g E ∈ U}
  have op : IsOpen A := by
    simp only [A, Set.setOf_exists, Set.setOf_and]
    exact isOpen_iUnion fun g => isOpen_const.inter (hu.preimage (relabel_cont g))
  refine isOpen_induced_iff.mpr ⟨(read '' Aᶜ)ᶜ, (cl _ op.isClosed_compl).isOpen_compl, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨D, hd, eq⟩ := y.property
    have mem : D ∈ A := by
      by_contra no
      exact hy ⟨D, no, eq⟩
    obtain ⟨g, a, u⟩ := mem
    refine ⟨⟨relabel g D, stable g a D hd⟩, u, Subtype.ext ?_⟩
    exact ((h _ _).mpr ⟨g, a, rfl⟩).symm.trans eq
  rintro ⟨E, e, rfl⟩ ⟨D, no, eq⟩
  obtain ⟨g, a, ge⟩ := (h D E.val).mp eq
  exact no ⟨g, a, ge.symm ▸ (show E.val ∈ U from e)⟩

theorem project_frontier (m : Marking I) (S : Set (Table I)) (h : Faithful m read)
    (ct : Continuous read) (cl : IsClosedMap read) (stable : Stable m S)
    (B : Set (read '' S)) :
    project read S ⁻¹' frontier B = frontier (project read S ⁻¹' B) :=
  (project_open m S h cl stable).preimage_frontier_eq_frontier_preimage (project_cont S ct) B

assert_kernel_only project_cont
assert_kernel_only project_open
assert_kernel_only project_frontier

end
end TetraStereo.Combinatorics.RingBoundary

import TetraStereo.Combinatorics.UniversalRingBoundaryLabels
import TetraStereo.Combinatorics.UniversalRingBoundaryProjection
import TetraStereo.Combinatorics.UniversalRingBoundaryRegular
import TetraStereo.Combinatorics.UniversalRingBoundaryProbes

/-!
# A single relative boundary in the actual range of a finite sensor

The regular part of the output is defined solely by local constancy
of the number of distinct labelled representatives. No cutoff on
symmetry order, genericity, smoothness or dimension is required.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Filter Set Topology
noncomputable section

variable {I Y : Type} [Fintype I] [DecidableEq I] [TopologicalSpace Y]
  (m : Marking I) (S : Set (Table I)) {read : Table I → Y}

def steady (read : Table I → Y) (M : Set Y) : Set M :=
  {y | ∀ᶠ z : M in 𝓝 y, labelCount read z.val = labelCount read y.val}

theorem steady_iff (h : Faithful m read) (ct : Continuous read) (cl : IsClosedMap read)
    (stable : Stable m S) (D : S) :
    project read S D ∈ steady read (read '' S) ↔ ¬ Emerges m S D := by
  rw [count_change m S h,not_frequently]
  simp only [ne_eq,not_not]
  rw [steady,Set.mem_setOf_eq,← (project_open m S h cl stable).map_nhds_eq
    (x := D) (project_cont S ct).continuousAt,Filter.eventually_map]
  rfl

theorem steady_frontier (h : Faithful m read) (ct : Continuous read) (cl : IsClosedMap read)
    (stable : Stable m S) (D : S) :
    project read S D ∈ frontier (steady read (read '' S)) ↔ Emerges m S D := by
  have pre : project read S ⁻¹' steady read (read '' S) = {E | ¬ Emerges m S E} :=
    Set.ext fun E => steady_iff m S h ct cl stable E
  rw [← Set.mem_preimage,project_frontier m S h ct cl stable,pre,regular_boundary]

/-- When a protocol has no labels, every relabelling of each admissible
shape represents the same observation, even if the original constraints
were specified using a distinguished labelling. -/
def saturation (read : Table I → Y) (S : Set (Table I)) := read ⁻¹' (read '' S)

omit [Fintype I] [DecidableEq I] [TopologicalSpace Y] in
theorem saturation_stable (h : Faithful m read) : Stable m (saturation read S) := by
  intro g a E e
  have eq := (h E (relabel g E)).mpr ⟨g,a,rfl⟩
  change read (relabel g E) ∈ read '' S
  rw [← eq]
  exact e

def onBoundary (read : Table I → Y) (M : Set Y) (y : Y) :=
  ∃ hy : y ∈ M, (⟨y,hy⟩ : M) ∈ frontier (steady read M)

theorem unlabelled_iff (h : Faithful m read) (ct : Continuous read) (cl : IsClosedMap read)
    (D : S) :
    onBoundary read (read '' S) (read D.val) ↔
      Emerges m (saturation read S) ⟨D.val,D.val,D.property,rfl⟩ := by
  have img : read '' saturation read S = read '' S := by
    refine Set.Subset.antisymm ?_ (Set.image_mono (Set.subset_preimage_image _ _))
    exact Set.image_preimage_subset _ _
  let E : saturation read S := ⟨D.val,D.val,D.property,rfl⟩
  rw [← img,← steady_frontier m _ h ct cl (saturation_stable m S h) E]
  exact ⟨fun ⟨_,f⟩ => f,fun f => ⟨(project read _ E).property,f⟩⟩

/-- Finite integer-grid polynomial probes plus one size coordinate. -/
def sensor := sized (Probes.read m)

theorem sensor_iff (D : S) :
    onBoundary (sensor m) (sensor m '' S) (sensor m D.val) ↔
      ∀ W ∈ 𝓝 D.val, ¬ Set.InjOn (sensor m) (W ∩ saturation (sensor m) S) := by
  have h : Faithful m (sensor m) := sized_faithful (Probes.faithful m)
  rw [unlabelled_iff m S h (sized_cont (Probes.continuous_read m))
    (sized_closed (Probes.continuous_read m)), ← boundary_iff]
  exact branch_iff m _ h (saturation_stable m S h) _

theorem sensor_frontier (stable : Stable m S) (D : S) :
    project (sensor m) S D ∈ frontier (steady (sensor m) (sensor m '' S)) ↔ Emerges m S D :=
  steady_frontier m S (sized_faithful (Probes.faithful m))
    (sized_cont (Probes.continuous_read m)) (sized_closed (Probes.continuous_read m)) stable D

assert_kernel_only steady_iff
assert_kernel_only steady_frontier
assert_kernel_only saturation_stable
assert_kernel_only unlabelled_iff
assert_kernel_only sensor_iff
assert_kernel_only sensor_frontier

end
end TetraStereo.Combinatorics.RingBoundary

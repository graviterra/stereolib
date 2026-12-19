import TetraStereo.Combinatorics.UniversalRingBoundaryLaw

/-!
# The neighborhood infimum formula for local degree

Compare Haïssinsky and Pilgrim, Coarse expanding conformal dynamics,
§2.1. The supremum here ranges over entries of the window, hence
over all values attained there, with repetitions irrelevant.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Filter Set Topology
noncomputable section
open scoped Classical

variable {I Y : Type} [Fintype I] [DecidableEq I] (m : Marking I)
  (S : Set (Table I)) {read : Table I → Y}

def localIndex (read : Table I → Y) (S : Set (Table I)) (D : S) : ℕ :=
  sInf ((fun B => sSup (localSizes read (B ∩ S))) '' {B | B ∈ 𝓝 D.val})

theorem index_eq (h : Faithful m read) (D : S) {k : ℕ} (degree : LocalDegree read S D k) :
    localIndex read S D = k := by
  obtain ⟨W,w,peakAt⟩ := degree
  apply IsLeast.csInf_eq
  refine ⟨⟨W,w,(peakAt W w Subset.rfl).csSup_eq⟩,?_⟩
  rintro _ ⟨B,b,rfl⟩
  let F (E : Table I) := (groupList m).image (fun g => relabel g E)
  have cover (E) : B ∩ S ∩ {P | read E = read P} ⊆ (F E : Set (Table I)) := by
    rintro P ⟨_,ep⟩
    obtain ⟨g,a,rfl⟩ := (h _ _).mp ep
    exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,rfl⟩
  have bd : BddAbove (localSizes read (B ∩ S)) := by
    refine ⟨(groupList m).card,?_⟩
    rintro _ ⟨E,e,rfl⟩
    exact (Set.ncard_le_ncard (cover E) (F E).finite_toSet).trans
      (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le)
  obtain ⟨E,e,eq⟩ := (peakAt (W ∩ B) (inter_mem w b) inter_subset_left).1
  have mem : E ∈ B ∩ S := ⟨e.1.2,e.2⟩
  apply le_csSup_of_le bd (mem_image_of_mem _ mem)
  rw [← eq]
  exact Set.ncard_le_ncard (fun _ p => ⟨⟨p.1.1.2,p.1.2⟩,p.2⟩) ((F E).finite_toSet.subset (cover E))

theorem index_frontier (D : S) :
    let r := sensor m
    let A := saturation r S
    let x : A := ⟨D.val,D.val,D.property,rfl⟩
    onBoundary r (r '' S) (r D.val) ↔ 1 < localIndex r A x := by
  obtain ⟨_,_,_,_,_,degree,_,_,eq⟩ := ring_law m S D
  intro r A x
  have h : Faithful m r := sized_faithful (Probes.faithful m)
  rw [index_eq m A (read := r) h x degree]
  exact eq

assert_kernel_only index_eq
assert_kernel_only index_frontier

end
end TetraStereo.Combinatorics.RingBoundary

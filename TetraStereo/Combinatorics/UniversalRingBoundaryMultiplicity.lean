import TetraStereo.Combinatorics.UniversalRingBoundaryMetric

/-!
# Counting the nearby relabelled distance tables

The stabilizer at a limiting report D acts on any nearby table E by
reindexing. Locally the stabilizer of E is contained in that of D,
so the resulting number of distinct tables is the exact index. The
tables counted lie in the ambient distance space. No invariance of
the input family under relabelling is needed for this count.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Filter Topology
noncomputable section

variable {I : Type}

def relabel (g : Perm I) (D : Table I) : Table I := fun ij => D (g ij.1, g ij.2)

variable [Fintype I] [DecidableEq I] (m : Marking I) (S : Set (Table I))

open scoped Classical

private theorem fiber_size (D E : S) (h : fixes m S E ⊆ fixes m S D)
    (g : Perm I) (hg : g ∈ fixes m S D) :
    (fixes m S E).card =
      ((fixes m S D).filter (fun k => relabel k E.val = relabel g E.val)).card := by
  obtain ⟨ag,dg⟩ := (mem_fixes m S D g).mp hg
  refine Finset.card_bij' (fun r _ => g.trans r) (fun k _ => g.symm.trans k) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨ar,dr⟩ := (mem_fixes m S D r).mp (h hr)
    have er := ((mem_fixes m S E r).mp hr).2
    refine Finset.mem_filter.mpr ⟨(mem_fixes m S D _).mpr ⟨ag.trans ar,?_⟩,?_⟩
    · intro i j
      exact (dr (g i) (g j)).trans (dg i j)
    · funext ij
      exact er (g ij.1) (g ij.2)
  · intro k hk
    obtain ⟨hk,eq⟩ := Finset.mem_filter.mp hk
    have ak := ((mem_fixes m S D k).mp hk).1
    refine (mem_fixes m S E _).mpr ⟨ag.symm.trans ak,?_⟩
    intro i j
    have arg := congrFun eq (g.symm i,g.symm j)
    simpa only [relabel, Equiv.trans_apply, Equiv.apply_symm_apply] using arg
  · intro r _
    ext i
    simp
  · intro k _
    ext i
    simp

/-- A nearby table splits the limit symmetry into equal-sized fibers.
Each fiber has exactly as many labels as there are surviving permutations. -/
theorem multiplicity (D E : S) (h : fixes m S E ⊆ fixes m S D) :
    ((fixes m S D).image (fun g => relabel g E.val)).card * (fixes m S E).card =
      (fixes m S D).card := by
  let f := fun g : Perm I => relabel g E.val
  let T := (fixes m S D).image f
  have into : (fixes m S D : Set (Perm I)).MapsTo f T := by
    intro g hg
    exact Finset.mem_image_of_mem f hg
  calc
    _ = ∑ _ ∈ T, (fixes m S E).card := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ t ∈ T, ((fixes m S D).filter (fun g => f g = t)).card := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
      exact fiber_size m S D E h g hg
    _ = _ := (Finset.card_eq_sum_card_fiberwise into).symm

theorem locally_multiplicity (D : S) :
    ∀ᶠ E in 𝓝 D, ((fixes m S D).image (fun g => relabel g E.val)).card * (fixes m S E).card =
      (fixes m S D).card :=
  (locally_subset (fixes m S) (closed_fixes m S) D).mono fun E h => multiplicity m S D E h

theorem locally_dvd (D : S) :
    ∀ᶠ E in 𝓝 D, (fixes m S E).card ∣ (fixes m S D).card := by
  apply (locally_multiplicity m S D).mono
  intro E eq
  exact ⟨_, eq.symm.trans (Nat.mul_comm _ _)⟩

/-- A gain occurs precisely when there are arbitrarily close reports
with at least two distinct copies under the limiting stabilizer.
The neighboring reports belong to S. Their copies are ambient tables. -/
theorem emerges_iff_copies (D : S) :
    Emerges m S D ↔ ∃ᶠ E in 𝓝 D,
      1 < ((fixes m S D).image (fun g => relabel g E.val)).card := by
  have no : D ∉ below (fixes m S) (fixes m S D).card := lt_irrefl (fixes m S D).card
  have out : D ∉ interior (below (fixes m S) (fixes m S D).card) :=
    fun h => no (interior_subset h)
  rw [← boundary_iff, frontier, Set.mem_diff, and_iff_left out, mem_closure_iff_frequently]
  have eq : ∀ᶠ E in 𝓝 D, E ∈ below (fixes m S) (fixes m S D).card ↔
      1 < ((fixes m S D).image (fun g => relabel g E.val)).card := by
    apply (locally_multiplicity m S D).mono
    intro E h
    have pos : 0 < (fixes m S E).card := Finset.card_pos.mpr
      ⟨Equiv.refl I, (mem_fixes m S E _).mpr ⟨Allowed.refl m,fun _ _ => rfl⟩⟩
    change (fixes m S E).card < (fixes m S D).card ↔ _
    rw [← h,lt_mul_iff_one_lt_left pos]
  constructor
  · intro h
    exact (h.and_eventually eq).mono fun _ t => t.2.mp t.1
  · intro h
    exact (h.and_eventually eq).mono fun _ t => t.2.mpr t.1

assert_kernel_only locally_dvd
assert_kernel_only emerges_iff_copies
assert_kernel_only multiplicity
assert_kernel_only locally_multiplicity

end
end TetraStereo.Combinatorics.RingBoundary

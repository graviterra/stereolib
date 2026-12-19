import TetraStereo.Combinatorics.UniversalRingBoundaryMetric

/-!
# The common frontier of all locally stable symmetry types

In an arbitrary feasible family, retaining exactly the same stabilizer
throughout some neighborhood is an open dense condition. Failure of
local stability is its relative frontier. Different open pieces may
have different stabilizers, even nontrivial ones. No smoothness, global
connectedness or free variation of the sites is required.
-/

namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Set Filter Topology
noncomputable section

section General
variable {X G : Type*} [TopologicalSpace X] [Fintype G]
    (F : X → Finset G) (hc : ∀ g, IsClosed {y | g ∈ F y})

include hc

/-- The entire finite set of symmetries is locally constant. -/
theorem no_gain_iff (x : X) : ¬ Gain F x ↔ ∀ᶠ y in 𝓝 x, F y = F x := by
  constructor
  · intro no
    have keep : ∀ᶠ y in 𝓝 x, ∀ g, g ∈ F x → g ∈ F y := by
      rw [eventually_all]
      intro g
      by_cases h : g ∈ F x
      · have away : x ∉ closure {y | g ∉ F y} := fun e => no ⟨g,h,e⟩
        rw [mem_closure_iff_frequently,not_frequently] at away
        exact away.mono fun y hy _ => not_not.mp hy
      · exact Eventually.of_forall fun _ hg => (h hg).elim
    exact ((locally_subset F hc x).and keep).mono fun _ h =>
      Finset.Subset.antisymm h.1 (fun {_} => h.2 _)
  · rintro stay ⟨g,hg,cl⟩
    obtain ⟨y,hy,e⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually stay).exists
    exact hy (e.symm ▸ hg)

omit [Fintype G] in
private theorem stable_eq :
    {x | ¬ Gain F x} = ⋂ g, (frontier {x | g ∈ F x})ᶜ := by
  ext x
  simp only [mem_setOf_eq, Gain, mem_iInter, mem_compl_iff,
    frontier_eq_closure_inter_closure, fun g => (hc g).closure_eq, mem_inter_iff,
    Set.compl_setOf, not_exists, not_and]

theorem stable_open : IsOpen {x | ¬ Gain F x} := by
  rw [stable_eq F hc]
  exact isOpen_iInter_of_finite fun _ => isClosed_frontier.isOpen_compl

theorem stable_dense : Dense {x | ¬ Gain F x} := by
  classical
  have finite (s : Finset G) : Dense (⋂ g ∈ s, (frontier {x | g ∈ F x})ᶜ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert g s _ ih =>
      rw [Finset.set_biInter_insert]
      exact (interior_eq_empty_iff_dense_compl.mp (interior_frontier (hc g))).inter_of_isOpen_left
        ih isClosed_frontier.isOpen_compl
  rw [stable_eq F hc]
  simpa using finite Finset.univ

theorem stable_frontier (x : X) :
    x ∈ frontier {y | ¬ Gain F y} ↔ Gain F x := by
  rw [frontier,(stable_dense F hc).closure_eq,(stable_open F hc).interior_eq]
  simp

end General

variable {I : Type} [Fintype I] [DecidableEq I] (m : Marking I) (S : Set (Table I))

theorem regular_iff (D : S) :
    ¬ Emerges m S D ↔ ∀ᶠ E in 𝓝 D, fixes m S E = fixes m S D := by
  rw [emerges_gain, no_gain_iff _ (closed_fixes m S)]

theorem regular_dense : Dense {D : S | ¬ Emerges m S D} := by
  simp only [emerges_gain]
  exact stable_dense _ (closed_fixes m S)

theorem regular_open : IsOpen {D : S | ¬ Emerges m S D} := by
  simp only [emerges_gain]
  exact stable_open _ (closed_fixes m S)

theorem regular_boundary (D : S) :
    D ∈ frontier {E : S | ¬ Emerges m S E} ↔ Emerges m S D := by
  simp only [emerges_gain]
  exact stable_frontier _ (closed_fixes m S) D

/-- The gain can be detected using only nearby locally stable reports. -/
theorem emerges_from_regular (D : S) :
    Emerges m S D ↔ ∃ᶠ E in 𝓝 D,
      (fixes m S E).card < (fixes m S D).card ∧ ¬ Emerges m S E := by
  let L := below (fixes m S) (fixes m S D).card
  let R := {E : S | ¬ Emerges m S E}
  have no : D ∉ L := lt_irrefl (fixes m S D).card
  have out : D ∉ interior L := fun h => no (interior_subset h)
  have eq : closure L = closure (L ∩ R) := by
    refine Set.Subset.antisymm ?_ (closure_mono inter_subset_left)
    exact closure_minimal ((regular_dense m S).open_subset_closure_inter
      (below_open _ (closed_fixes m S) _)) isClosed_closure
  rw [← boundary_iff]
  change D ∈ frontier L ↔ ∃ᶠ E in 𝓝 D, E ∈ L ∩ R
  rw [frontier,mem_diff,and_iff_left out,eq,mem_closure_iff_frequently]

/-- One fixed proper subgroup occurs on open neighborhoods arbitrarily
close to the limiting report. This makes no path or connectedness claim. -/
theorem emerges_one_type (D : S) :
    Emerges m S D ↔ ∃ B : Finset (Perm I), B ⊂ fixes m S D ∧
      D ∈ closure (interior {E : S | fixes m S E = B}) := by
  rw [emerges_from_regular]
  constructor
  · intro h
    have many : ∃ᶠ E in 𝓝 D, ∃ B ∈ (fixes m S D).powerset,
        B.card < (fixes m S D).card ∧ E ∈ interior {T : S | fixes m S T = B} := by
      apply (h.and_eventually (locally_subset _ (closed_fixes m S) D)).mono
      intro E he
      exact ⟨fixes m S E, Finset.mem_powerset.mpr he.2, he.1.1,
        mem_interior_iff_mem_nhds.mpr ((regular_iff m S E).mp he.1.2)⟩
    obtain ⟨B,hB,hfreq⟩ := (frequently_exists_finset _).mp many
    obtain ⟨_,lt,_⟩ := hfreq.exists
    exact ⟨B,⟨Finset.mem_powerset.mp hB,fun sub => lt.not_ge (Finset.card_le_card sub)⟩,
      mem_closure_iff_frequently.mpr (hfreq.mono fun _ hE => hE.2)⟩
  · rintro ⟨B,sub,h⟩
    apply (mem_closure_iff_frequently.mp h).mono
    intro E he
    have eq : E ∈ {T : S | fixes m S T = B} := interior_subset he
    change fixes m S E = B at eq
    exact ⟨eq.symm ▸ Finset.card_lt_card sub,(regular_iff m S E).mpr (by
      rw [eq]
      exact mem_interior_iff_mem_nhds.mp he)⟩

assert_kernel_only emerges_from_regular
assert_kernel_only emerges_one_type
assert_kernel_only no_gain_iff
assert_kernel_only stable_open
assert_kernel_only stable_dense
assert_kernel_only stable_frontier
assert_kernel_only regular_iff
assert_kernel_only regular_dense
assert_kernel_only regular_open
assert_kernel_only regular_boundary

end
end TetraStereo.Combinatorics.RingBoundary

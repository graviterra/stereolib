import TetraStereo.KernelOnly
import Mathlib.Topology.Maps.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finset.Card

/-!
# New symmetries and the frontier of a symmetry stratum

No regularity of the admissible family is assumed. It may itself be
a subspace cut out by rigid bonds, contact tests or discrete choices.
Only the fixed set of each individual candidate must be closed.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Set Filter Topology
noncomputable section

variable {X G : Type*} [TopologicalSpace X] [Fintype G]
  (F : X → Finset G)

/-- At least one symmetry at x is broken by admissible neighbors
arbitrarily close to x. A symmetry locked throughout a neighborhood
does not by itself qualify as an emergence. -/
def Gain (x : X) : Prop :=
  ∃ g ∈ F x, x ∈ closure {y | g ∉ F y}

def below (k : ℕ) : Set X := {y | (F y).card < k}

variable (hc : ∀ g, IsClosed {y | g ∈ F y})
include hc

theorem locally_subset (x : X) : ∀ᶠ y in 𝓝 x, F y ⊆ F x := by
  change ∀ᶠ y in 𝓝 x, ∀ g, g ∈ F y → g ∈ F x
  rw [eventually_all]
  intro g
  by_cases h : g ∈ F x
  · exact Eventually.of_forall fun _ _ => h
  have e : ∀ᶠ y in 𝓝 x, g ∉ F y := (hc g).isOpen_compl.mem_nhds h
  exact e.mono fun _ hg h' => (hg h').elim

theorem below_open (k : ℕ) : IsOpen (below F k) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact (locally_subset F hc x).mono fun _ h => lt_of_le_of_lt (Finset.card_le_card h) hx

theorem gain_iff (x : X) : Gain F x ↔ x ∈ frontier (below F (F x).card) := by
  have no : x ∉ below F (F x).card := lt_irrefl (F x).card
  have out : x ∉ interior (below F (F x).card) := fun hx => no (interior_subset hx)
  rw [frontier, Set.mem_diff, and_iff_left out]
  constructor
  · rintro ⟨g,hg,cl⟩
    apply mem_closure_iff_frequently.mpr
    apply ((mem_closure_iff_frequently.mp cl).and_eventually (locally_subset F hc x)).mono
    intro y h
    exact Finset.card_lt_card ⟨h.2,fun sub => h.1 (sub hg)⟩
  intro cl
  by_contra h
  have retain : ∀ᶠ y in 𝓝 x, ∀ g, g ∈ F x → g ∈ F y := by
    rw [eventually_all]
    intro g
    by_cases hg : g ∈ F x
    · have out : x ∉ closure {y | g ∉ F y} := fun t => h ⟨g,hg,t⟩
      rw [mem_closure_iff_frequently, not_frequently] at out
      exact out.mono fun y hy _ => not_not.mp hy
    exact Eventually.of_forall fun _ ht => (hg ht).elim
  obtain ⟨y,hy,sub⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually retain).exists
  exact (not_lt.mpr (Finset.card_le_card (show F x ⊆ F y from fun {_} => sub _))) hy

/-- Transfer to a measurement space with its relative topology.
The map is open onto the reports being considered and its fibers
determine the number of symmetries, not necessarily their names. -/
theorem measured_iff {Y : Type*} [TopologicalSpace Y] (read : X → Y)
    (ct : Continuous read) (op : IsOpenMap read)
    (counts : ∀ x y, read x = read y → (F x).card = (F y).card) (x : X) :
    Gain F x ↔ read x ∈ frontier (read '' below F (F x).card) := by
  have sat : read ⁻¹' (read '' below F (F x).card) = below F (F x).card := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro y ⟨z,hz,e⟩
    change (F y).card < _
    rw [← counts z y e]
    exact hz
  rw [gain_iff F hc, ← Set.mem_preimage, op.preimage_frontier_eq_frontier_preimage ct, sat]

assert_kernel_only locally_subset
assert_kernel_only below_open
assert_kernel_only gain_iff
assert_kernel_only measured_iff

end
end TetraStereo.Combinatorics.RingBoundary

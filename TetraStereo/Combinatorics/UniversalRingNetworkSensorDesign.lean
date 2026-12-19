import TetraStereo.Combinatorics.UniversalRingNetworkSensorCounts
import TetraStereo.Combinatorics.UniversalRingNetworkSensorShort
import TetraStereo.Combinatorics.UniversalRingNetworkSensorLower
import Mathlib.Data.Nat.Log

/-!
# Exact cost of recovering a distribution of surviving symmetries

A fixed test counts the records on which a given list of symmetries
survives together. The test indexed by the empty list is the total mass.
There is one necessary and sufficient test per subgroup. The least
maximum list length is the largest minimum generator count among subgroups.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open scoped Classical

variable {M : Type} [Fintype M] [Group M]

theorem log_cover (M : Type) [Fintype M] [Group M] :
    generatedWithin M (Nat.log 2 (Nat.card M)) := by
  intro H
  obtain ⟨T,_,bound,e⟩ := short_generators (H : Set M).toFinset
  rw [Set.coe_toFinset,Subgroup.closure_eq] at bound e
  refine ⟨T, (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.card_pos.ne')).mpr ?_,e⟩
  exact bound.trans (Nat.card_le_card_of_injective (fun x : H => x.val) Subtype.val_injective)

variable [Fintype (Subgroup M)]

def census (f : Subgroup M → ℕ) (U : Finset M) : ℕ :=
  counts id f U

theorem from_all (f g : Subgroup M → ℕ) (h : ∀ U, census f U = census g U) : f = g := by
  funext H
  have a := recover_populations (K := id) (L := id) (w := f) (v := g)
    (log_cover M) (fun U _ => h U) H
  simpa [population] using a

def identifies (Q : Finset (Finset M)) :=
  ∀ f g : Subgroup M → ℕ, (∀ U ∈ Q, census f U = census g U) → f = g

theorem design_iff (Q : Finset (Finset M)) :
    identifies Q ↔ ∀ H : Subgroup M, ∃ U ∈ Q, Subgroup.closure (U : Set M) = H := by
  constructor
  · intro h H
    by_contra missing
    obtain ⟨f,g,a,b,w⟩ := exclusive_group H
    have eq := h f g fun U m => by
      have ne : Subgroup.closure (U : Set M) ≠ H := fun e => missing ⟨U,m,e⟩
      simpa only [if_neg ne,add_zero] using w U
    rw [eq,b] at a
    contradiction
  intro h f g same
  apply from_all
  intro T
  obtain ⟨U,m,e⟩ := h (Subgroup.closure (T : Set M))
  exact (same_generated id f e).symm.trans ((same U m).trans (same_generated id g e))

theorem query_lower {Q : Finset (Finset M)} (h : identifies Q) :
    Fintype.card (Subgroup M) ≤ Q.card := by
  let r : Q → Subgroup M := fun U => Subgroup.closure (U.val : Set M)
  have onto : Function.Surjective r := by
    intro H
    obtain ⟨U,m,e⟩ := (design_iff Q).mp h H
    exact ⟨⟨U,m⟩,e⟩
  simpa using Fintype.card_le_of_surjective r onto

/-- The same design attains the minimum number of tests and the
minimum maximum test order. No independence of flags is assumed. -/
theorem optimal_design (M : Type) [Fintype M] [Group M] [Fintype (Subgroup M)] (d : ℕ) :
    (∃ Q : Finset (Finset M), identifies Q ∧ Q.card = Fintype.card (Subgroup M) ∧
      ∀ U ∈ Q, U.card ≤ d) ↔ generatedWithin M d := by
  constructor
  · rintro ⟨Q,ok,_,bound⟩ H
    obtain ⟨U,m,e⟩ := (design_iff Q).mp ok H
    exact ⟨U,bound U m,e⟩
  intro h
  unfold generatedWithin at h
  choose u small gen using h
  let Q := Finset.univ.image u
  have ok : identifies Q :=
    (design_iff Q).mpr fun H => ⟨u H,Finset.mem_image_of_mem u (Finset.mem_univ H),gen H⟩
  refine ⟨Q,ok,le_antisymm (Finset.card_image_le.trans (by simp)) (query_lower ok),?_⟩
  intro U m
  obtain ⟨H,_,rfl⟩ := Finset.mem_image.mp m
  exact small H

theorem full_order (d : ℕ) :
    (∀ f g : Subgroup M → ℕ,
      (∀ U : Finset M, U.card ≤ d → census f U = census g U) → f = g) ↔
      generatedWithin M d := by
  constructor
  · intro h H
    by_contra bad
    obtain ⟨f,g,_,a,b,c⟩ := hidden_group d H bad
    rw [h f g c,b] at a
    contradiction
  intro h f g ht
  funext H
  have a := recover_populations (K := id) (L := id) (w := f) (v := g) h ht H
  simpa [population] using a

assert_kernel_only log_cover
assert_kernel_only from_all
assert_kernel_only design_iff
assert_kernel_only query_lower
assert_kernel_only optimal_design
assert_kernel_only full_order
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint

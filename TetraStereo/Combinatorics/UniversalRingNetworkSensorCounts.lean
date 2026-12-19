import TetraStereo.Combinatorics.UniversalRingNetworkSensorJoint

/-!
# From low order coincidence counts to exact populations

An order d measurement counts simultaneous survival of up to d chosen
permutations. For a whole ensemble these counts do not identify which
records witnessed them. We recover the exact histogram nevertheless.
The weights can belong to any cancellative additive commutative monoid.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open scoped Classical

variable {M R A B : Type} [Group M] [AddCancelCommMonoid R]
  [Fintype A] [Fintype B]

def generatedWithin (M : Type) [Group M] (d : ℕ) :=
  ∀ H : Subgroup M, ∃ S : Finset M, S.card ≤ d ∧ Subgroup.closure (S : Set M) = H

def amount (K : A → Subgroup M) (w : A → R) (U N : Finset M) : R :=
  ∑ a, if (U : Set M) ⊆ (K a : Set M) ∧ Disjoint (N : Set M) (K a : Set M) then w a else 0

theorem amount_split (K : A → Subgroup M) (w : A → R) (U N : Finset M) (g : M) :
    amount K w U (insert g N) + amount K w (insert g U) N = amount K w U N := by
  unfold amount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : g ∈ K a <;>
    simp [Set.insert_subset_iff, Set.disjoint_insert_left, h]

def counts (K : A → Subgroup M) (w : A → R) (U : Finset M) : R :=
  ∑ a, if (U : Set M) ⊆ (K a : Set M) then w a else 0

theorem amount_empty (K : A → Subgroup M) (w : A → R) (U : Finset M) :
    amount K w U ∅ = counts K w U := by
  simp [amount,counts]

theorem same_generated (K : A → Subgroup M) (w : A → R) {U T : Finset M}
    (e : Subgroup.closure (T : Set M) = Subgroup.closure (U : Set M)) :
    counts K w T = counts K w U := by
  apply Finset.sum_congr rfl
  intro a _
  have h := (Subgroup.closure_le (K a) (k := (T : Set M))).symm.trans
    ((iff_of_eq (congrArg (fun H : Subgroup M => H ≤ K a) e)).trans (Subgroup.closure_le (K a)))
  simp only [h]

variable {K : A → Subgroup M} {L : B → Subgroup M} {w : A → R} {v : B → R} {d : ℕ}

theorem mixed_counts (cover : generatedWithin M d)
    (h : ∀ U : Finset M, U.card ≤ d → counts K w U = counts L v U) (U N : Finset M) :
    amount K w U N = amount L v U N := by
  induction N using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨T,b,e⟩ := cover (Subgroup.closure (U : Set M))
    rw [amount_empty,amount_empty,← same_generated K w e,← same_generated L v e,h T b]
  | @insert g N _ ih =>
    refine add_right_cancel (b := amount K w (insert g U) N) ?_
    rw [amount_split,ih U,ih (insert g U),amount_split]

def population (K : A → Subgroup M) (w : A → R) (H : Subgroup M) : R :=
  ∑ a, if K a = H then w a else 0

theorem exact_population [Fintype M] (K : A → Subgroup M) (w : A → R) (H : Subgroup M) :
    amount K w (H : Set M).toFinset ((H : Set M)ᶜ).toFinset = population K w H := by
  apply Finset.sum_congr rfl
  intro a _
  have e : (H : Set M) ⊆ (K a : Set M) ∧ Disjoint (H : Set M)ᶜ (K a : Set M) ↔ K a = H := by
    rw [Set.disjoint_left]
    exact ⟨fun b => le_antisymm (fun g j => Classical.byContradiction fun n => b.2 n j) b.1,
      fun eq => by rw [eq]; exact ⟨Subset.rfl,fun _ n m => n m⟩⟩
  simp only [Set.coe_toFinset,e]

theorem recover_populations [Fintype M] (cover : generatedWithin M d)
    (h : ∀ U : Finset M, U.card ≤ d → counts K w U = counts L v U) (H : Subgroup M) :
    population K w H = population L v H := by
  rw [← exact_population,← exact_population]
  exact mixed_counts cover h _ _

assert_kernel_only amount_split
assert_kernel_only amount_empty
assert_kernel_only same_generated
assert_kernel_only mixed_counts
assert_kernel_only exact_population
assert_kernel_only recover_populations
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint

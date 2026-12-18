import TetraStereo.Combinatorics.UniversalMolClarSweep50Rank
import TetraStereo.Combinatorics.UniversalMolClarSweepExtra
import TetraStereo.Combinatorics.UniversalMolClarFlows50

/-! # Two settings on fifty sites

One Z setting and one setting with X on R12 and R19 recover every
mixed X/Z probability on this graph. Both the total number of entries
and the number required after the entire Z table are minimal.
-/
namespace TetraStereo.Clar.Patch50
open Packed Stripe Columns Finset MvPolynomial
open scoped Classical
noncomputable section

abbrev Form := Poly (Sites Idx)
abbrev Tickets := Menu 90046 39
def more (k : Fin 39) := additions extraTests bothX k

theorem census : Census G.edge (outcome chartRows) 90046 more :=
  ⟨stair,augment,double_bound⟩

theorem z_rank : zRank G.edge = 90047 := census.rank

theorem count : Nat.card (Double G.edge) = 90086 := census.size

theorem grid_more (k : Fin 39) (i) : more k i ∈ grid := grid_mixed extraTests bothX k.val i

def ticket (j : Tickets) : Event Idx where
  y := point (outcome chartRows) more j
  grid := by cases j with
             | inl k => exact point_grid _
             | inr k => exact grid_more k
  neg := []
  nd := by simp
  valid := by simp

theorem two_settings (j : Tickets) (i : Sites Idx) : (ticket j).y i = 0 ↔
    (∃ k, j = .inr k) ∧ (i = .inr 12 ∨ i = .inr 19) := by
  cases j with
  | inl k =>
    change pt _ _ = 0 ↔ _
    simp [pt]
    split <;> simp
  | inr k =>
    change mixed extraTests bothX k.val i = 0 ↔ _
    cases i <;> simp [mixed,bothX,spin] <;> split_ifs <;> simp_all <;> tauto

theorem read_probabilities {I : Type*} [Fintype I] {E : I → I → Prop} {U : Type*}
    (L : U → Event I) (pos : ∀ i, (L i).neg = [])
    (r : Complete E (fun i => sample (L i).y)) :
    Complete E (fun i => (L i).probability) := by
  intro f g hf hg k
  exact r _ _ hf hg fun i => congrArg Complex.re ((positive_iff hf hg (L i) (pos i)).mp (k i))

theorem complete : Complete G.edge (fun j => (ticket j).probability) :=
  read_probabilities ticket (fun _ => rfl) (census.complete chart grid_more)

theorem lower_bound {I : Type*} [Fintype I] {E : I → I → Prop} (c : Chart E)
    {T : Type*} [Fintype T] {L : T → Poly (Sites I) →ₗ[ℝ] ℝ} (ok : Complete E L) :
    Nat.card (Double E) - 1 ≤ Fintype.card T := by
  rw [Nat.card_eq_fintype_card]
  exact ok.lower c

theorem least {T : Type*} [Fintype T] {L : T → Form →ₗ[ℝ] ℝ} (ok : Complete G.edge L) :
    90085 ≤ Fintype.card T := by
  have b := lower_bound chart ok
  rw [count] at b
  exact b

theorem size : Fintype.card Tickets = 90085 := by simp [Tickets,Menu]

theorem needed {T : Type*} [Fintype T] {L : T → Form →ₗ[ℝ] ℝ}
    (k : ∀ f g, PhysicalData G.edge f → PhysicalData G.edge g →
      (∀ u, sample (pt u) f = sample (pt u) g) → (∀ j, L j f = L j g) → f = g) :
    39 ≤ Fintype.card T := census.required chart k

assert_kernel_only z_rank
assert_kernel_only count
assert_kernel_only two_settings
assert_kernel_only complete
assert_kernel_only least
assert_kernel_only needed
end
end TetraStereo.Clar.Patch50


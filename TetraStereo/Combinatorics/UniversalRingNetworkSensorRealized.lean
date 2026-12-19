import TetraStereo.Combinatorics.UniversalRingNetworkSensorDesign
import TetraStereo.Combinatorics.UniversalRingNetworkSensorRegular

/-!
# An exact population experiment on one fixed framework

The test family Q determines the histogram of relative contact symmetries
in every sufficiently small window precisely if it generates every subgroup.
The lower bound holds even inside an arbitrarily small specified window.
The number of copies of a pose is its natural-number weight.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open scoped Classical
namespace Regular

variable {M : Type} [Group M]

def valid {A : Type} (p : Node M → V) (U : Set (Node M → V)) (q : A → Node M → V) :=
  ∀ a, q a ∈ U ∧ legal Bond p (fun _ => True) (q a) ∧ free (table (q a))

def determines (p : Node M → V) (U : Set (Node M → V)) (Q : Finset (Finset M)) :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (q : A → Node M → V) (z : B → Node M → V)
    (f : A → ℕ) (g : B → ℕ),
    valid p U q → valid p U z →
    (∀ T ∈ Q, counts (seen ∘ q) f T = counts (seen ∘ z) g T) →
    ∀ H, population (seen ∘ q) f H = population (seen ∘ z) g H

variable [Fintype M]

theorem enough (p : Node M → V) (U : Set (Node M → V)) {Q : Finset (Finset M)}
    (span : ∀ H : Subgroup M, ∃ T ∈ Q, Subgroup.closure (T : Set M) = H) :
    determines p U Q := by
  intro A B _ _ q z f g _ _ a H
  refine recover_populations (log_cover M) ?_ H
  intro S _
  obtain ⟨T,m,e⟩ := span (Subgroup.closure (S : Set M))
  exact (same_generated _ f e).symm.trans ((a T m).trans (same_generated _ g e))

theorem sharp (M : Type) [Group M] [Fintype M] [Fintype (Subgroup M)] :
    ∃ p : Node M → V, Function.Injective p ∧
      (∃ g ∈ support Bond, g ≠ 1 ∧ Preserved (table p) g) ∧ seen p = ⊤ ∧
      ∀ U ∈ 𝓝 p, ∀ Q : Finset (Finset M),
        determines p U Q ↔ ∀ H : Subgroup M, ∃ T ∈ Q, Subgroup.closure (T : Set M) = H := by
  obtain ⟨p,i,m,t,w⟩ := universal M
  refine ⟨p,i,m,t,fun U u Q => ⟨?_,enough p U⟩⟩
  intro h
  have pick (H : Subgroup M) : ∃ q, q ∈ U ∧ legal Bond p (fun _ => True) q ∧
      free (table q) ∧ seen q = H := by
    obtain ⟨q,a,b⟩ := frequently_iff.mp (w H) u
    exact ⟨q,a,b⟩
  choose q a l b z using pick
  have r : valid p U q := fun H => ⟨a H,l H,b H⟩
  have eq : seen ∘ q = id := funext z
  apply (design_iff Q).mp
  intro f g agree
  funext H
  have all := h q q f g r r
  rw [eq] at all
  simpa [population] using all agree H

assert_kernel_only enough
assert_kernel_only sharp
end Regular
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint

import TetraStereo.Combinatorics.UniversalHingeGenericEdge
import TetraStereo.Combinatorics.UniversalHingeGenericScene
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Cleaning an arbitrary finite placement inside any open constraint

The same one-parameter line handles every degeneracy, including a fully
collapsed placement. All but finitely many parameters give clean scenes.
Along the sequence of parameters 1/(n+1), every sufficiently late term
is clean and stays inside any prescribed neighborhood of the input. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]

theorem generic_cofinite (p : I → V) :
    ∀ᶠ t in cofinite, Function.Injective (nudge p t) ∧ Clean (completeScene (nudge p t)) := by
  have pairs : ∀ᶠ t in cofinite, ∀ i j, i ≠ j → nudge p t i ≠ nudge p t j := by
    simp only [eventually_all]
    exact fun _ _ h => nudge_pair p h
  have triples : ∀ᶠ t in cofinite, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Bent (nudge p t i) (nudge p t j) (nudge p t k) := by
    simp only [eventually_all]
    exact fun _ _ _ h g f => nudge_bent p h g f
  have fours : ∀ᶠ t in cofinite, ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      Good (nudge p t i) (nudge p t j) (nudge p t k) (nudge p t l) := by
    simp only [eventually_all]
    exact fun _ _ _ _ h g f a b c => nudge_good p h g f a b c
  filter_upwards [pairs,triples,fours] with t h g f
  have inj : Function.Injective (nudge p t) :=
    fun i j e => Classical.byContradiction fun ne => h i j ne e
  exact ⟨inj,complete_clean _ inj g f⟩

theorem generic_sequence {U : Set (I → V)} (h : IsOpen U) {p : I → V} (m : p ∈ U) :
    ∀ᶠ n : ℕ in atTop, let y := nudge p (1/((n:ℝ)+1)); y ∈ U ∧ Function.Injective y ∧ Clean (completeScene y) := by
  have inj : Function.Injective (fun n : ℕ => 1/((n:ℝ)+1)) := by
    intro n k e
    simp at e
    exact e
  have co : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop cofinite :=
    inj.tendsto_cofinite.mono_left atTop_le_cofinite
  have mem : ∀ᶠ t in 𝓝 (0:ℝ), nudge p t ∈ U :=
    (h.preimage (nudge_continuous p)).mem_nhds (by simpa)
  exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually mem).and
    (co.eventually (generic_cofinite p))

theorem generic_open {U : Set (I → V)} (h : IsOpen U) {p : I → V} (m : p ∈ U) :
    ∃ y ∈ U, Function.Injective y ∧ Clean (completeScene y) := by
  obtain ⟨n,ok⟩ := (generic_sequence h m).exists
  exact ⟨_,ok⟩

assert_kernel_only generic_cofinite
assert_kernel_only generic_sequence
assert_kernel_only generic_open
end
end TetraStereo.Combinatorics.Universal.Hinge

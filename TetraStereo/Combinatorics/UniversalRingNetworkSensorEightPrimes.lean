import TetraStereo.Combinatorics.UniversalRingNetworkSensorEightCurves
import Mathlib.RingTheory.Ideal.Operations

/-! # Exactly two minimal primes at the contact-preserving branch point -/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorEight
open HexagonStrip Filter Topology Set Equiv Recover Flex Sensor Eight Eight.Site
open SensorAnalytic
noncomputable section

def branch (k : Bool) := identities ((𝓝 (0:ℝ)).map (fun t => table (swing k t)))

theorem prime_branch (k : Bool) : (branch k).IsPrime :=
  (swing_chart k).prime (mem_univ _)

theorem restriction (k : Bool) : identities L ≤ branch k := by
  intro p m
  rw [L,germ,mem_id,eventually_map,eventually_inf_principal] at m
  rw [branch,mem_id,eventually_map]
  filter_upwards [(swing_tends k).eventually m,
    (swing_tends k).eventually stable,(swing_tends k).eventually embedded_near] with t z w a
  exact z ⟨⟨swing_locked k t,a.1,trivial⟩,w⟩

theorem decompose : identities L = branch false ⊓ branch true := by
  refine le_antisymm (le_inf (restriction _) (restriction _)) ?_
  intro p m
  have onCurve (k : Bool) (t : ℝ) : MvPolynomial.eval (table (swing k t)) p = 0 := by
    have b : p ∈ branch k := by cases k; exact m.1; exact m.2
    exact ((swing_chart k).identity_iff (mem_univ 0) p).mp b t (mem_univ t)
  rw [L,germ,mem_id,eventually_map,eventually_inf_principal]
  apply Eventually.of_forall
  intro q h
  obtain ⟨k,t,e⟩ := cover h.1.1 h.1.2.1
  rw [e]
  exact onCurve k t

theorem branches : (identities L).minimalPrimes = {branch false,branch true} := by
  have sub : (identities L).minimalPrimes ⊆ {branch false,branch true} := by
    intro P h
    have p := h.1.1
    have m := h.1.2
    rw [decompose] at m
    rcases p.inf_le.mp m with l|r
    · exact Or.inl ((h.2 ⟨prime_branch _,restriction _⟩ l).antisymm l)
    exact Or.inr ((h.2 ⟨prime_branch _,restriction _⟩ r).antisymm r)
  obtain ⟨P,h,Q,g,n,_,_⟩ := two_components
  refine Set.Subset.antisymm sub ?_
  have choose {J} (a : J ∈ (identities L).minimalPrimes) : J = branch false ∨ J = branch true :=
    sub a
  rcases choose h with rfl|rfl <;> rcases choose g with rfl|rfl
  · exact (n rfl).elim
  · exact insert_subset h (singleton_subset_iff.mpr g)
  · exact insert_subset g (singleton_subset_iff.mpr h)
  exact (n rfl).elim

theorem exact_two :
    ∃ P Q, (identities L).minimalPrimes = {P,Q} ∧ P ≠ Q ∧
      swaps ∩ forced P = {A} ∧ swaps ∩ forced Q = {B} := by
  obtain ⟨P,h,Q,g,n,e,f⟩ := two_components
  refine ⟨P,Q,?_,n,e,f⟩
  rw [branches] at h g ⊢
  simp only [mem_insert_iff,mem_singleton_iff] at h g
  rcases h with rfl|rfl <;> rcases g with rfl|rfl
  · exact (n rfl).elim
  · rfl
  · exact Set.pair_comm _ _
  exact (n rfl).elim

assert_kernel_only prime_branch
assert_kernel_only restriction
assert_kernel_only decompose
assert_kernel_only branches
assert_kernel_only exact_two

end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorEight


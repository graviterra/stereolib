import TetraStereo.Combinatorics.UniversalRingNetworkSensorProduct

/-!
# Exact number of configurations for joint loss

Requirements may differ between slots. Each slot gets an actual
placement in the requested neighbourhood. Its distances are all
taken from that same placement. Only the permutation is shared.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
variable {I J : Type} [Finite I] {p : I → V}
  {A : (I → V) → Prop} {bond : I → I → Prop}

/-- A single neighbourhood works simultaneously for all possible
subgroups and all masks. -/
theorem dominated (L : Filter (Table I)) :
    ∀ᶠ E in L, ∃ P ∈ (identities L).minimalPrimes, forced P ⊆ mask E := by
  classical
  have all : ∀ᶠ E in L, ∀ S : Set (Perm I), mask E = S →
      ∃ P ∈ (identities L).minimalPrimes, forced P ⊆ S := by
    rw [eventually_all]
    intro S
    by_cases h : ∃ᶠ E in L, mask E = S
    · exact Eventually.of_forall fun _ _ => below h
    exact (not_frequently.mp h).mono fun _ n e => (n e).elim
  exact all.mono fun _ a => a _ rfl

def breaks (B : Set (Perm I)) (q : J → I → V) :=
  ∀ g ∈ B, ∃ j, ¬ Preserved (table (q j)) g

def samples (bond : I → I → Prop) (p : I → V) (A : (I → V) → Prop)
    (W : J → (I → V) → Prop) (B : Set (Perm I)) :=
  ∀ U ∈ 𝓝 p, ∃ q : J → I → V, (∀ j, q j ∈ U ∧ legal bond p A (q j) ∧ W j (q j)) ∧
    breaks B q

def cover (bond : I → I → Prop) (p : I → V) (A : (I → V) → Prop)
    (W : J → (I → V) → Prop) (B : Set (Perm I)) :=
  ∃ P : J → Ideal (Polys I), (∀ j, P j ∈ (identities (germ bond p A (W j))).minimalPrimes) ∧
    ∀ g ∈ B, ∃ j, g ∉ forced (P j)

/-- This equivalence holds for every budget (use J = Fin n), including zero. -/
theorem samples_iff [Finite J] (W : J → (I → V) → Prop) (B : Set (Perm I)) :
    samples bond p A W B ↔ cover bond p A W B := by
  constructor
  · intro s
    have a : ∀ᶠ q in 𝓝 p, ∀ j, (legal bond p A q ∧ W j q) →
        ∃ P ∈ (identities (germ bond p A (W j))).minimalPrimes, forced P ⊆ mask (table q) := by
      rw [eventually_all]
      intro j
      have e := dominated (germ bond p A (W j))
      rwa [germ,eventually_map,eventually_inf_principal] at e
    obtain ⟨U,u,f⟩ := eventually_iff_exists_mem.mp a
    obtain ⟨q,h,k⟩ := s U u
    choose P prime le using fun j => f _ (h j).1 j (h j).2
    refine ⟨P,prime,fun g b => ?_⟩
    obtain ⟨j,n⟩ := k g b
    exact ⟨j,fun t => n (le j t)⟩
  rintro ⟨P,h,k⟩ U u
  have pick (j : J) :
      ∃ q ∈ U, (legal bond p A q ∧ W j q) ∧ mask (table q) = forced (P j) := by
    have e := (in_germ _).mp (attain (h j))
    exact frequently_iff.mp e u
  choose q v data using pick
  refine ⟨q,fun j => ⟨v j,(data j).1⟩,fun g b => ?_⟩
  obtain ⟨j,n⟩ := k g b
  exact ⟨j,fun t => n ((data j).2 ▸ (show g ∈ mask (table (q j)) from t))⟩

assert_kernel_only dominated
assert_kernel_only samples_iff
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor

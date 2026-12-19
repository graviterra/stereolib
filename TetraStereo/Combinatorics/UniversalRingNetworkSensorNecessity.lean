import TetraStereo.Combinatorics.UniversalRingNetworkSensorProduct

/-!
# Possible versus unavoidable observational survival

For a fixed graph and reference the same pair of polynomial tests works
on the entire legal family, in every neighbourhood of the reference,
or along any supplied filter of deformations. The failure side includes
all legal positions violating W, even the geometrically symmetric ones.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
variable {I : Type} [Fintype I] (bond : I → I → Prop) (p : I → V)
  (A W : (I → V) → Prop) (B : Finset (Perm I))

def stratum (L : Filter (I → V)) :=
  identities (Filter.map table (L ⊓ 𝓟 {q | legal bond p A q ∧ W q}))

theorem possible (L : Filter (I → V)) :
    (∃ᶠ q in L, (legal bond p A q ∧ W q) ∧ loses (↑B) q) ↔
      obstruction B ∉ stratum bond p A W L := by
  rw [stratum,product_iff,frequently_map,frequently_inf_principal]
  rfl

/-- Survival on every destruction, together with existence of a destruction. -/
theorem unavoidable (L : Filter (I → V)) :
    ((∃ᶠ q in L, legal bond p A q ∧ loses (↑B) q) ∧
      ∀ᶠ q in L, legal bond p A q → loses (↑B) q → W q) ↔
      obstruction B ∉ stratum bond p A W L ∧
      obstruction B ∈ stratum bond p A (fun z => ¬W z) L := by
  have neg : (∀ᶠ q in L, legal bond p A q → loses (↑B) q → W q) ↔
      obstruction B ∈ stratum bond p A (fun z => ¬W z) L := by
    have h := not_congr (possible bond p A (fun z => ¬W z) B L)
    rw [not_frequently,not_not] at h
    rw [← h]
    constructor
    · exact fun h => h.mono fun _ t z => z.1.2 (t z.1.1 z.2)
    exact fun h => h.mono fun _ t l b => Classical.byContradiction fun n => t ⟨⟨l,n⟩,b⟩
  rw [← neg,← possible]
  constructor
  · exact fun h => ⟨(h.1.and_eventually h.2).mono fun _ t =>
      ⟨⟨t.1.1,t.2 t.1.1 t.1.2⟩,t.1.2⟩,h.2⟩
  exact fun h => ⟨h.1.mono fun _ t => ⟨t.1.1,t.2⟩,h.2⟩

/-- One bit per side of the observation. Both nonzero tests succeed
exactly when the observation can be retained and can also be lost. -/
theorem contingent (L : Filter (I → V)) :
    ((∃ᶠ q in L, (legal bond p A q ∧ W q) ∧ loses (↑B) q) ∧
      ∃ᶠ q in L, (legal bond p A q ∧ ¬W q) ∧ loses (↑B) q) ↔
      obstruction B ∉ stratum bond p A W L ∧
      obstruction B ∉ stratum bond p A (fun z => ¬W z) L :=
  and_congr (possible _ _ _ _ _ _) (possible _ _ _ _ _ _)

theorem global_unavoidable :
    ((∃ q, legal bond p A q ∧ loses (↑B) q) ∧
      ∀ q, legal bond p A q → loses (↑B) q → W q) ↔
      obstruction B ∉ stratum bond p A W ⊤ ∧
      obstruction B ∈ stratum bond p A (fun z => ¬W z) ⊤ := by
  have h := unavoidable bond p A W B (𝓟 Set.univ)
  rw [frequently_principal,eventually_principal] at h
  simpa only [Set.mem_univ,true_and,forall_const,principal_univ] using h

theorem local_unavoidable :
    ((∃ᶠ q in 𝓝 p, legal bond p A q ∧ loses (↑B) q) ∧
      ∀ᶠ q in 𝓝 p, legal bond p A q → loses (↑B) q → W q) ↔
      obstruction B ∉ identities (germ bond p A W) ∧
      obstruction B ∈ identities (germ bond p A (fun z => ¬W z)) :=
  unavoidable bond p A W B (𝓝 p)

assert_kernel_only possible
assert_kernel_only unavoidable
assert_kernel_only contingent
assert_kernel_only global_unavoidable
assert_kernel_only local_unavoidable
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor

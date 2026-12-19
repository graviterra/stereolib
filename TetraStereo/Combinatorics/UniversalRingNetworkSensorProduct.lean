import TetraStereo.Combinatorics.UniversalRingNetworkSensorSurvival

/-!
# A single obstruction polynomial and its factorization

One factor per requested geometric loss. A product can vanish on a
whole observation stratum even though none of its factors do.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open MvPolynomial

variable {I : Type} [Fintype I] {L : Filter (Table I)}

def defect (g : Perm I) : Polys I := ∑ x : I × I, (gap g x.1 x.2)^2

def obstruction (B : Finset (Perm I)) : Polys I := ∏ g ∈ B, defect g

theorem defect_zero (E : Table I) (g : Perm I) :
    eval E (defect g) = 0 ↔ Preserved E g := by
  simp only [defect,map_sum,map_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ,forall_true_left,Prod.forall,sq_eq_zero_iff,gap_zero,Preserved]

theorem product_nonzero (E : Table I) (B : Finset (Perm I)) :
    eval E (obstruction B) ≠ 0 ↔ ∀ g ∈ B, ¬ Preserved E g := by
  simp only [obstruction,map_prod,Finset.prod_ne_zero_iff,Ne,defect_zero]

theorem product_iff (L : Filter (Table I)) (B : Finset (Perm I)) :
    obstruction B ∉ identities L ↔ ∃ᶠ E in L, ∀ g ∈ B, ¬ Preserved E g := by
  simp only [← product_nonzero,mem_id,Filter.Frequently,not_not,Ne]

theorem product_survival (bond : I → I → Prop) (p : I → V)
    (A W : (I → V) → Prop) (B : Finset (Perm I)) :
    (∃ᶠ q in 𝓝 p, (legal bond p A q ∧ W q) ∧ loses (B : Set (Perm I)) q) ↔
      obstruction B ∉ identities (germ bond p A W) := by
  rw [product_iff,in_germ]
  rfl

theorem one_component (h : (identities L).IsPrime) (B : Set (Perm I)) :
    (∃ᶠ E in L, ∀ g ∈ B, ¬ Preserved E g) ↔
      ∀ g ∈ B, ∃ᶠ E in L, ¬ Preserved E g := by
  constructor
  · exact fun t g a => t.mono fun _ e => e g a
  intro t
  rw [criterion]
  have p : identities L ∈ (identities L).minimalPrimes :=
    ⟨⟨h,le_rfl⟩,fun _ a _ => a.2⟩
  exact ⟨_,p,Set.disjoint_left.mpr fun g a b =>
    (t g a) (((forced_id L g).mp b).mono fun _ e k => k e)⟩

/-- Each member of a minimally impossible set needs its own component.
This is a lower bound even when no branch parametrizations are known. -/
theorem private_components (B : Set (Perm I))
    (bad : ¬ ∃ᶠ E in L, ∀ g ∈ B, ¬ Preserved E g)
    (minimal : ∀ g ∈ B, ∃ᶠ E in L, ∀ k ∈ B \ {g}, ¬ Preserved E k) :
    ∃ f : B → (identities L).minimalPrimes, Function.Injective f ∧
      ∀ g : B, B ∩ forced (f g).val = {g.val} := by
  have one (g : B) : ∃ P : (identities L).minimalPrimes, B ∩ forced P.val = {g.val} := by
    obtain ⟨P,p,d⟩ := (criterion L _).mp (minimal g g.property)
    have a : ¬ Disjoint B (forced P) := fun e => bad ((criterion _ _).mpr ⟨P,p,e⟩)
    rw [Set.not_disjoint_iff] at a
    obtain ⟨x,u,v⟩ := a
    have only {z} (m : z ∈ B) (n : z ∈ forced P) : z = g.val :=
      Classical.byContradiction fun h => Set.disjoint_left.mp d ⟨m,h⟩ n
    refine ⟨⟨P,p⟩,Set.Subset.antisymm (fun _ w => only w.1 w.2) ?_⟩
    rw [singleton_subset_iff,← only u v]
    exact ⟨u,v⟩
  choose f hf using one
  refine ⟨f,?_,hf⟩
  intro i j e
  apply Subtype.ext
  exact Set.singleton_eq_singleton_iff.mp ((hf i).symm.trans (by rw [e,hf]))

assert_kernel_only defect_zero
assert_kernel_only product_nonzero
assert_kernel_only product_iff
assert_kernel_only product_survival
assert_kernel_only one_component
assert_kernel_only private_components
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor

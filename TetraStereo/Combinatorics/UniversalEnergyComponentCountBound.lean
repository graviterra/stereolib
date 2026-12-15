import TetraStereo.Combinatorics.UniversalEnergyComponentCountCentre
import TetraStereo.Combinatorics.UniversalEnergyTameRoots
import Mathlib.Topology.Separation.Regular

/-!
# A uniform local-minimum bound controls the number of components

No local connectedness is assumed. Given finitely many different
components, separate them by disjoint clopen neighbourhoods in the
compact space. A generic centre gives different minimum values on all
these neighbourhoods. Each value is a local minimum on the entire space.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.ComponentCount

open Set Filter Topology

variable {ι X : Type} [TopologicalSpace X]

theorem cells [Finite ι] [T2Space X] [CompactSpace X] (e : ι ↪ ConnectedComponents X) :
    ∃ C : ι → Set X, (∀ i, IsClopen (C i)) ∧ (∀ i, (C i).Nonempty) ∧
      ∀ i j, i ≠ j → Disjoint (C i) (C j) := by
  classical
  choose x rep using fun i => ConnectedComponents.surjective_coe (e i)
  have separate (i j : ι) :
      ∃ S : Set X, IsClopen S ∧ x i ∈ S ∧ (i ≠ j → x j ∉ S) := by
    by_cases h : i = j
    · exact ⟨univ,isClopen_univ,mem_univ _,fun ne => (ne h).elim⟩
    have out : x j ∉ connectedComponent (x i) := by
      intro hm
      have eq : ConnectedComponents.mk (x j) = ConnectedComponents.mk (x i) :=
        ConnectedComponents.coe_eq_coe'.mpr hm
      rw [rep,rep] at eq
      exact h (e.injective eq.symm)
    rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at out
    obtain ⟨⟨S,hs,hi⟩,hj⟩ := not_forall.mp out
    exact ⟨S,hs,hi,fun _ => hj⟩
  choose S hs hi hj using separate
  let R i := ⋂ j, S i j
  have hr (i) : IsClopen (R i) := isClopen_iInter_of_finite (hs i)
  let T (i j : ι) := if i = j then R i else (R j)ᶜ
  have ht (i j : ι) : IsClopen (T i j) := by
    unfold T
    split
    · exact hr _
    exact (hr _).compl
  refine ⟨fun i => ⋂ j, T i j,fun i => isClopen_iInter_of_finite (ht i),?_,?_⟩
  · intro i
    refine ⟨x i,mem_iInter.mpr fun j => ?_⟩
    by_cases h : i = j
    · simp only [T,if_pos h]; exact mem_iInter.mpr (hi i)
    simp only [T,if_neg h]
    exact fun bad => hj j i (Ne.symm h) (mem_iInter.mp bad i)
  intro i j h
  apply disjoint_left.mpr
  intro z zi zj
  have a := mem_iInter.mp zi j
  have b := mem_iInter.mp zj j
  simp only [T,if_neg h] at a
  simp only [T,if_pos rfl] at b
  exact a b

private theorem local_from_open {K : Set X} {C : Set K} (ho : IsOpen C)
    {d : X → ℝ} {w : X} (hw : w ∈ Subtype.val '' C) (low : IsMinOn d (Subtype.val '' C) w) :
    d w ∈ minValues K d := by
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨v,hv,rfl⟩ := hw
  refine ⟨v,v.property,rfl,?_⟩
  change ∀ᶠ z in 𝓝[K] (v:X), d v ≤ d z
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hv)]
    with z hz zu
  exact low ⟨⟨z,hz⟩,zu,rfl⟩

variable {α : Type} [Fintype α] (xs : List α) (full : ∀ i, i ∈ xs)
  {K : Set (α → ℝ)} (compact : IsCompact K)

include full compact

theorem many_minima [Finite ι] (e : ι ↪ ConnectedComponents K) :
    ∃ c : α → ℝ, Nonempty (ι ↪ minValues K (q xs c)) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  obtain ⟨C,cl,ne,disj⟩ := cells e
  let A i := Subtype.val '' C i
  have ha (i) : IsCompact (A i) := (cl i).isClosed.isCompact.image continuous_subtype_val
  have na (i) : (A i).Nonempty := (ne i).image _
  have da (i j) (h : i ≠ j) : Disjoint (A i) (A j) := by
    apply disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    exact disjoint_left.mp (disj i j h) hu ((show v = u from Subtype.ext eq) ▸ hv)
  obtain ⟨c,hc⟩ := (generic_centres xs full A ha na da).nonempty
  have cont : Continuous (q xs c) := continuous_delta _ _
  choose w hw low using fun i => (ha i).exists_isMinOn (na i) cont.continuousOn
  let f (i : ι) : minValues K (q xs c) :=
    ⟨_,local_from_open (cl i).isOpen (hw i) (low i)⟩
  have lt (i j : ι) (better : c ∈ wins xs (A i) (A j)) : (f i).val < (f j).val := by
    obtain ⟨v,hv,good⟩ := better
    exact (low i hv).trans_lt (good _ (hw j))
  refine ⟨c,⟨⟨f,?_⟩⟩⟩
  intro i j eq
  by_contra h
  have same : (f i).val = (f j).val := congrArg Subtype.val eq
  exact (hc i j h).elim (fun b => (lt i j b).ne same)
    (fun b => (lt j i b).ne same.symm)

theorem bound {N : ℕ}
    (uniform : ∀ c, (minValues K (q xs c)).Finite ∧ (minValues K (q xs c)).ncard ≤ N) :
    Finite (ConnectedComponents K) ∧ Nat.card (ConnectedComponents K) ≤ N := by
  have le (J : Type) [Finite J] (e : J ↪ ConnectedComponents K) : Nat.card J ≤ N := by
    obtain ⟨c,⟨f⟩⟩ := many_minima xs full compact e
    haveI := (uniform c).1.to_subtype
    exact (Nat.card_le_card_of_injective f f.injective).trans (uniform c).2
  haveI fin : Finite (ConnectedComponents K) := by
    by_contra h
    haveI : Infinite (ConnectedComponents K) := ⟨h⟩
    have bad := le (Fin (N+1)) (Fin.valEmbedding.trans (Infinite.natEmbedding _))
    simp at bad
  exact ⟨fin,le _ (Function.Embedding.refl _)⟩

assert_kernel_only cells
assert_kernel_only many_minima
assert_kernel_only bound

end TetraStereo.Combinatorics.Universal.Energy.ComponentCount

import TetraStereo.Combinatorics.UniversalRingNetworkFastReplay
import TetraStereo.Combinatorics.UniversalRingNetworkForkHidden
import TetraStereo.Combinatorics.UniversalRingNetworkForkMove

/-!
# Three and only three locked masks in every neighbourhood

The central symmetry contains two independent flips. The exact lock
forces at least one flip to survive. Each flip can be broken on its
own by a real motion as close to the centre as desired, so every
neighbourhood has the same full three-mask spectrum.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Fork
open Equiv Set Filter Topology HexagonStrip Recover Flex Site

variable {E : Table Site}

private theorem picture (e : E ∈ family Bond (table base)) (g : Perm Site) :
    g ∈ mask E ↔ g = 1 ∨ (g = A ∧ A ∈ mask E) ∨ (g = B ∧ B ∈ mask E) ∨
      (g = AB ∧ A ∈ mask E ∧ B ∈ mask E) := by
  constructor
  · intro h
    have near : relabel g E ∈ cell (table base) := ((relabel_iff _ _).mpr h).symm ▸ e.1
    rcases four ((reflects e.1 g).mp near) with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨rfl,h⟩)
    · exact .inr (.inr (.inl ⟨rfl,h⟩))
    refine .inr (.inr (.inr ⟨rfl,?_⟩))
    rcases unavoidable e with a|b
    · exact ⟨a,fun i j => (a (B i) (B j)).symm.trans (h i j)⟩
    have ba : AB = B * A := by ext i; cases i <;> rfl
    rw [ba] at h
    exact ⟨fun i j => (b (A i) (A j)).symm.trans (h i j),b⟩
  rintro (rfl|⟨rfl,a⟩|⟨rfl,b⟩|⟨rfl,a,b⟩)
  · exact fun _ _ => rfl
  · exact a
  · exact b
  exact fun i j => (a (B i) (B j)).trans (b i j)

private theorem left_only (e : E ∈ family Bond (table base)) (b : B ∉ mask E) :
    mask E = ↑({1,A} : Finset (Perm Site)) := by
  have a := (unavoidable e).resolve_right b
  ext g
  rw [picture e]
  simp [a,b]

private theorem right_only (e : E ∈ family Bond (table base)) (a : A ∉ mask E) :
    mask E = ↑({1,B} : Finset (Perm Site)) := by
  have b := (unavoidable e).resolve_left a
  ext g
  rw [picture e]
  simp [a,b]

private theorem both_flips (e : E ∈ family Bond (table base)) (a : A ∈ mask E)
    (b : B ∈ mask E) : mask E = ↑({1,A,B,AB} : Finset (Perm Site)) := by
  ext g
  rw [picture e]
  simp [a,b]

theorem three_masks {U : Set (Table Site)} (hu : U ∈ 𝓝 (table base)) :
    Represents forkMasks (family Bond (table base) ∩ U) := by
  have stay : ∀ᶠ q in 𝓝 base,
      Locked Bond base q → table q ∈ family Bond (table base) ∩ U := by
    have inside : ∀ᶠ q in 𝓝 base, table q ∈ cell (table base) ∩ U :=
      (continuous_table.tendsto base) (inter_mem ((cell_open _).mem_nhds (center _)) hu)
    filter_upwards [inside,keep_injective base_injective] with q h inj lock
    exact ⟨⟨h.1,⟨q,inj,rfl⟩,lock⟩,h.2⟩
  intro S
  simp only [forkMasks,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl)
    · obtain ⟨q,⟨k,ne⟩,s⟩ := (move_v.and_eventually stay).exists
      exact ⟨table q,s k,left_only (s k).1 (fun h => ne (h v c).symm)⟩
    · obtain ⟨q,⟨k,ne⟩,s⟩ := (move_u.and_eventually stay).exists
      exact ⟨table q,s k,right_only (s k).1 (fun h => ne (h u a).symm)⟩
    have e := center_mem Bond base_injective
    have a := ((all_candidates A).mpr (.inr (.inl rfl))).2
    have b := ((all_candidates B).mpr (.inr (.inr (.inl rfl)))).2
    exact ⟨table base,⟨e,mem_of_mem_nhds hu⟩,both_flips e a b⟩
  rintro ⟨E,⟨e,_⟩,eq⟩
  by_cases a : A ∈ mask E
  · by_cases b : B ∈ mask E
    · exact .inr (.inr (Finset.coe_injective (eq.symm.trans (both_flips e a b))))
    exact .inl (Finset.coe_injective (eq.symm.trans (left_only e b)))
  exact .inr (.inl (Finset.coe_injective (eq.symm.trans (right_only e a))))

theorem full_masks : Represents forkMasks (family Bond (table base)) := by
  simpa using three_masks (U := univ) univ_mem

theorem full_spectrum : spectrum atomList Bond inputD = forkMasks := by
  ext S
  rw [mem_spectrum atomList Bond inputD atomList_full,inputD_eq,full_masks]
  rfl

theorem near_spectrum : localSpectrum atomList Bond inputD = forkMasks := by
  obtain ⟨U,u,t⟩ := stable_germs (family Bond (table base)) (table base)
  ext S
  rw [mem_localSpectrum atomList Bond inputD atomList_full,inputD_eq,
    ← t U u Subset.rfl,three_masks u]

assert_kernel_only three_masks
assert_kernel_only full_masks
assert_kernel_only full_spectrum
assert_kernel_only near_spectrum

end TetraStereo.Combinatorics.RingBoundary.Network.Fork

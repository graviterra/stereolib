import TetraStereo.Combinatorics.UniversalHingeSpatial

/-! # The complete straight-line scene on a finite set of junctions

Each unordered pair occurs in both orientations. A coincident input
placement is permitted, though injectivity will be required for Clean. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]

def completeScene (p : I → V) : Scene where
  sites := Finset.univ.toList.map p
  bars := ((Finset.univ : Finset (I × I)).filter (fun x => x.1 ≠ x.2)).toList.map
    (fun x => (p x.1,p x.2))

theorem complete_mem (p : I → V) {a : V} :
    a ∈ (completeScene p).sites ↔ ∃ i, p i = a := by
  simp [completeScene]

theorem complete_site (p : I → V) (i : I) : p i ∈ (completeScene p).sites :=
  (complete_mem p).mpr ⟨i,rfl⟩

theorem complete_links_iff (p : I → V) {a b : V} :
    (completeScene p).Links a b ↔ ∃ i j, i ≠ j ∧ p i = a ∧ p j = b := by
  simp [Scene.Links,completeScene]

theorem complete_links (p : I → V) {i j : I} (h : i ≠ j) :
    (completeScene p).Links (p i) (p j) :=
  (complete_links_iff p).mpr ⟨i,j,h,rfl,rfl⟩

theorem complete_clean (p : I → V) (inj : Function.Injective p)
    (bent : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Bent (p i) (p j) (p k))
    (good : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      Good (p i) (p j) (p k) (p l)) : Clean (completeScene p) := by
  constructor
  · intro a b h
    obtain ⟨i,j,ij,rfl,rfl⟩ := (complete_links_iff p).mp h
    exact ⟨complete_site p _,complete_site p _,inj.ne ij⟩
  · intro a b c ha hb hc ab ac bc
    obtain ⟨i,rfl⟩ := (complete_mem p).mp ha
    obtain ⟨j,rfl⟩ := (complete_mem p).mp hb
    obtain ⟨k,rfl⟩ := (complete_mem p).mp hc
    exact bent i j k (ne_of_apply_ne p ab) (ne_of_apply_ne p ac) (ne_of_apply_ne p bc)
  intro a b c d h g far
  obtain ⟨i,j,ij,rfl,rfl⟩ := (complete_links_iff p).mp h
  obtain ⟨k,l,kl,rfl,rfl⟩ := (complete_links_iff p).mp g
  exact good i j k l ij (ne_of_apply_ne p far.1) (ne_of_apply_ne p far.2.1)
    (ne_of_apply_ne p far.2.2.1) (ne_of_apply_ne p far.2.2.2) kl

assert_kernel_only complete_mem
assert_kernel_only complete_site
assert_kernel_only complete_links_iff
assert_kernel_only complete_links
assert_kernel_only complete_clean
end
end TetraStereo.Combinatorics.Universal.Hinge

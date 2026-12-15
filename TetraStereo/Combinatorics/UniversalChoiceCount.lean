import TetraStereo.Combinatorics.UniversalChoiceCensus

/-! # The list length counts the actual real path classes -/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}
variable [DecidableEq α] [Fintype α] {xs : List α}

theorem census_equiv (full : ∀ i, i ∈ xs) (f : Formula α) :
    Nonempty (↥(census xs f).toFinset ≃ ZerothHomotopy (domain f)) := by
  classical
  let L := (census xs f).toFinset
  have occurs (r : L) : r.val ∈ census xs f := List.mem_toFinset.mp r.property
  have realize (r : L) : ∃ x : domain f, States r.val x.val := by
    obtain ⟨_,x,hx,ok⟩ := (verify_iff full _ _).mp (census_sound full (occurs r))
    exact ⟨⟨x,ok⟩,hx⟩
  choose pose ok using realize
  have belongs (r : L) (y : α → ℝ) :
      (block xs f r.val).Holds y ↔ JoinedIn (domain f) (pose r).val y :=
    block_iff full ((verify_iff full _ _).mp (census_sound full (occurs r))).1
      (ok r) (pose r).property y
  let Q : L → ZerothHomotopy (domain f) := fun r => Quotient.mk _ (pose r)
  refine ⟨Equiv.ofBijective Q ⟨?_,?_⟩⟩
  · intro r s eq
    have same := (joinedIn_iff_joined (pose r).property (pose s).property).mpr
      (show Joined (pose r) (pose s) from Quotient.exact eq)
    exact Subtype.ext (((census_partition full f _).mp (pose s).property).unique
      ⟨occurs r,(belongs r _).mpr same⟩
      ⟨occurs s,(belongs s _).mpr (JoinedIn.refl (pose s).property)⟩)
  intro q
  refine Quotient.inductionOn q ?_
  intro y
  obtain ⟨r,hr,hb⟩ := census_covers full (f := f) y.property
  let z : L := ⟨r,List.mem_toFinset.mpr hr⟩
  exact ⟨z,Quotient.sound ((joinedIn_iff_joined (pose z).property y.property).mp
    ((belongs z _).mp hb))⟩

theorem census_count (full : ∀ i, i ∈ xs) (f : Formula α) :
    (census xs f).length = Nat.card (ZerothHomotopy (domain f)) := by
  obtain ⟨e⟩ := census_equiv full f
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,
    List.toFinset_card_of_nodup (census_nodup full f)]

assert_kernel_only census_equiv
assert_kernel_only census_count
end TetraStereo.Combinatorics.Universal.Choice

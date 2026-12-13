import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TetraStereo.KernelOnly

/-! # Choosing a linear section that avoids prescribed points

Translation by a linear map with a prescribed evaluation gives bijections
between evaluation fibres at every nonzero argument. Thus fewer than
|J| prescribed values cannot block every linear map into J. Applying
this to the kernel of a surjection gives a section avoiding all missing
points and any optional extra exclusions within the same budget.
-/

namespace TetraStereo.Combinatorics.ContactSection

open Finset

variable (K : Type*) [Field K] {Q J G : Type*}
  [AddCommGroup Q] [Module K Q] [AddCommGroup J] [Module K J]

section Counting

variable [Fintype J] [Fintype (Q →ₗ[K] J)] [DecidableEq J]

def blocked (p : Q × J) : Finset (Q →ₗ[K] J) :=
  univ.filter fun f => f p.1 = p.2

omit [Fintype J] in
private theorem equal_counts {q : Q} (nz : q ≠ 0) (a b : J) :
    (blocked K (q,a)).card = (blocked K (q,b)).card := by
  have out : q ∉ (⊥ : Submodule K Q) := by simpa using nz
  obtain ⟨h,_,hh⟩ := LinearMap.exists_extend_of_notMem (K := K) 0 out (b-a)
  refine card_bij' (fun f _ => f + h) (fun f _ => f - h) ?_ ?_
    (fun f _ => add_sub_cancel_right f h) (fun f _ => sub_add_cancel f h)
  · intro f hf
    have ha : f q = a := (mem_filter.mp hf).2
    simp [blocked,ha,hh]
  · intro f hf
    have hb : f q = b := (mem_filter.mp hf).2
    simp [blocked,hb,hh]

/-- Exactly one in |J| linear maps takes a prescribed value at q ≠ 0. -/
theorem uniform (p : Q × J) (nz : p.1 ≠ 0) :
    Fintype.card J * (blocked K p).card = Fintype.card (Q →ₗ[K] J) := by
  obtain ⟨q,b⟩ := p
  have counts : Fintype.card (Q →ₗ[K] J) = ∑ a : J, (blocked K (q,a)).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := fun f : Q →ₗ[K] J => f q)
      (t := univ) (fun _ _ => mem_univ _)
  rw [counts]
  calc
    _ = ∑ _a : J, (blocked K (q,b)).card := by simp
    _ = _ := sum_congr rfl fun a _ => equal_counts K nz b a

end Counting

section Avoid

variable [Fintype Q] [Fintype J]

/-- Avoid a finite set of pairs with nonzero first coordinates. -/
theorem avoid (A : Finset (Q × J)) (nz : ∀ p ∈ A, p.1 ≠ 0)
    (small : A.card < Fintype.card J) :
    ∃ f : Q →ₗ[K] J, ∀ p ∈ A, f p.1 ≠ p.2 := by
  classical
  letI : Fintype (Q →ₗ[K] J) := Fintype.ofInjective
    (fun f : Q →ₗ[K] J => (f : Q → J)) DFunLike.coe_injective
  let C := A.biUnion (blocked K)
  have bound : C.card ≤ ∑ p ∈ A, (blocked K p).card := card_biUnion_le
  have strict : C.card < Fintype.card (Q →ₗ[K] J) := by
    have lt : Fintype.card J * C.card <
        Fintype.card J * Fintype.card (Q →ₗ[K] J) := calc
      _ ≤ Fintype.card J * ∑ p ∈ A, (blocked K p).card := Nat.mul_le_mul_left _ bound
      _ = ∑ _p ∈ A, Fintype.card (Q →ₗ[K] J) := by
        rw [mul_sum]
        exact sum_congr rfl fun p hp => uniform K p (nz p hp)
      _ = A.card * Fintype.card (Q →ₗ[K] J) := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right small Fintype.card_pos
    exact lt_of_not_ge fun ge => lt.not_ge (Nat.mul_le_mul_left _ ge)
  have notFull : ¬ univ ⊆ C := by
    intro sub
    have le := card_le_card sub
    rw [card_univ] at le
    exact strict.not_ge le
  obtain ⟨f,_,hf⟩ := not_subset.mp notFull
  exact ⟨f,fun p hp eq => hf (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)⟩

end Avoid

variable [Fintype Q] [AddCommGroup G] [Module K G]

/-- For any surjective linear map one can avoid a prescribed set of
nonzero points smaller than its kernel. Points in the kernel itself
cannot occur in the image of a section unless they are zero. -/
theorem section_avoiding (π : G →ₗ[K] Q) [Fintype (LinearMap.ker π)]
    (sur : Function.Surjective π) (bad : Finset G) (nz : (0 : G) ∉ bad)
    (small : bad.card < Fintype.card (LinearMap.ker π)) :
    ∃ σ : Q →ₗ[K] G, (∀ q, π (σ q) = q) ∧ ∀ q, σ q ∉ bad := by
  classical
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have right (q) : π (s q) = q := LinearMap.congr_fun hs q
  let δ := fun x : G => (⟨x - s (π x), by
    rw [LinearMap.mem_ker,map_sub,right,sub_self]⟩ : LinearMap.ker π)
  let A := (bad.filter (fun x => π x ≠ 0)).image fun x => (π x, δ x)
  have nonzero (p) (hp : p ∈ A) : p.1 ≠ 0 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hx).2
  have size : A.card < Fintype.card (LinearMap.ker π) :=
    (card_image_le.trans (card_filter_le _ _)).trans_lt small
  obtain ⟨f,hf⟩ := avoid K A nonzero size
  let σ := s + (LinearMap.ker π).subtype.comp f
  have sec (q) : π (σ q) = q := by
    change π (s q + (f q).val) = q
    rw [map_add,right,LinearMap.mem_ker.mp (f q).property,add_zero]
  refine ⟨σ,sec,fun q hq => ?_⟩
  by_cases z : q = 0
  · rw [z,map_zero] at hq
    exact nz hq
  have mem : (π (σ q), δ (σ q)) ∈ A :=
    mem_image.mpr ⟨σ q,mem_filter.mpr ⟨hq,by rwa [sec]⟩,rfl⟩
  apply hf _ mem
  apply Subtype.ext
  change (f (π (σ q))).val = σ q - s (π (σ q))
  rw [sec]
  exact (add_sub_cancel_left (s q) (f q).val).symm

/-- One simultaneous choice meets all the specified fibres and avoids
an extra set, which may be empty or a singleton. -/
theorem meets_fibres [Fintype G] [DecidableEq Q]
    (π : G →ₗ[K] Q) [Fintype (LinearMap.ker π)] (sur : Function.Surjective π)
    (M : Finset Q) (old : (0 : Q) ∉ M) (Y : Q → Finset G)
    (extra : Finset G) (nz : (0 : G) ∉ extra)
    [DecidableEq G]
    (budget : extra.card + (∑ i ∈ M, (univ.filter fun x => π x = i ∧ x ∉ Y i).card)
      < Fintype.card (LinearMap.ker π)) :
    ∃ σ : Q →ₗ[K] G, (∀ q, π (σ q) = q) ∧ (∀ q, σ q ∉ extra) ∧
      ∀ i ∈ M, σ i ∈ Y i := by
  let holes := fun i => univ.filter fun x => π x = i ∧ x ∉ Y i
  let bad := extra ∪ M.biUnion holes
  have good : (0 : G) ∉ bad := by
    intro h
    rcases mem_union.mp h with h | h
    · exact nz h
    · obtain ⟨i,hi,hole⟩ := mem_biUnion.mp h
      have eq : π 0 = i := (mem_filter.mp hole).2.1
      rw [map_zero] at eq
      exact old (eq.symm ▸ hi)
  have size : bad.card < Fintype.card (LinearMap.ker π) :=
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)).trans_lt budget
  obtain ⟨σ,sec,skip⟩ := section_avoiding K π sur bad good size
  refine ⟨σ,sec,fun q h => skip q (mem_union.mpr (.inl h)),fun i hi => ?_⟩
  by_contra h
  exact skip i (mem_union.mpr (.inr (mem_biUnion.mpr
    ⟨i,hi,mem_filter.mpr ⟨mem_univ _,sec i,h⟩⟩)))

assert_kernel_only TetraStereo.Combinatorics.ContactSection.uniform
assert_kernel_only TetraStereo.Combinatorics.ContactSection.avoid
assert_kernel_only TetraStereo.Combinatorics.ContactSection.section_avoiding
assert_kernel_only TetraStereo.Combinatorics.ContactSection.meets_fibres

end TetraStereo.Combinatorics.ContactSection

import TetraStereo.Combinatorics.UniversalMolClarStripIncidence

/-! # The number of concave corners on one sublattice

The local incidence count and the rank bound on the closed
region give a budget of one less than the cell count for the
interior right sites and concave right corners together.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P Q : Perm I}
  {a : Chart E} {B : Finset Point} {S : Finset (Face B)}
  (H : Region a P Q S)
include H

theorem Region.incidence (G : Solid a B) :
    (moved P Q).card + H.bends.card + 3 * (core a S).card ≤ 3 * S.card := by
  let cnt (r : I) := (S.filter fun f => r ∈ incident a f).card
  have lower (r : I) :
      (if r ∈ moved P Q then 1 else 0) + (if r ∈ H.bends then 1 else 0) +
      3 * (if r ∈ core a S then 1 else 0) ≤ cnt r := by
    by_cases m : r ∈ moved P Q
    · have t := (mem_moved _).mp m
      have n := mt (mem_core r).mp (H.changed_local t)
      have x : H.first r ∈ S.filter fun f => r ∈ incident a f :=
        mem_filter.mpr ⟨(H.start t).1,mem_filter.mpr ⟨mem_univ _,chosen H.hp r,rfl,rfl⟩⟩
      have y : H.last r ∈ S.filter fun f => r ∈ incident a f :=
        mem_filter.mpr ⟨(H.stop t).2,mem_filter.mpr ⟨mem_univ _,
          (line_side G R (.inl rfl) r _).mpr ⟨chosen H.hq r,rfl,rfl⟩⟩⟩
      rw [if_pos m,if_neg n]
      by_cases b : r ∈ H.bends
      · rw [if_pos b]
        exact Nat.succ_le_of_lt (one_lt_card.mpr ⟨_,x,_,y,(mem_filter.mp b).2⟩)
      rw [if_neg b]
      exact Nat.succ_le_of_lt (card_pos.mpr ⟨_,x⟩)
    have c : r ∉ H.bends := fun u => m (mem_filter.mp u).1
    rw [if_neg m,if_neg c]
    split
    · next h => exact local_three G H.out ((mem_core _).mp h)
    exact Nat.zero_le _
  have p : ∑ r, cnt r = 3 * S.card := by
    calc
      _ = ∑ r, ∑ f ∈ S, (if r ∈ incident a f then 1 else 0 : ℕ) := by
        simp only [sum_boole,Nat.cast_id,cnt]
      _ = ∑ f ∈ S, (incident a f).card := by
        rw [sum_comm];simp
      _ = 3 * S.card := by
        rw [sum_congr rfl (show ∀ f ∈ S, (incident a f).card = 3 from
          fun f h => three_right G f (fun e => H.out (e ▸ h)))]
        simp [Nat.mul_comm]
  have g := sum_le_sum (s := univ) fun r _ => lower r
  rw [p,sum_add_distrib,sum_add_distrib,← mul_sum] at g
  simpa using g

theorem Region.euler (G : Solid a B) :
    H.bends.card + (core a S).card + 1 ≤ S.card := by
  obtain ⟨r,h⟩ := H.one.active
  let U := moved P Q ∪ core a S
  have m : P r ∈ U.image P := mem_image_of_mem _ (mem_union_left _ ((mem_moved r).mpr h))
  have g := linear_bound G H (arcs a S) U (U.image P) m
    (fun _ he => H.right G ((mem_arcs _).mp he))
    (fun _ he => H.left G ((mem_arcs _).mp he)) (fun _ => (mem_arcs _).mp)
  rw [card_image_of_injective U P.injective] at g
  have u : U.card ≤ (moved P Q).card + (core a S).card := card_union_le ..
  have v := H.arc_bound G
  have w := H.incidence G
  omega

assert_kernel_only Region.euler
end
end TetraStereo.Clar.Hex.Strip

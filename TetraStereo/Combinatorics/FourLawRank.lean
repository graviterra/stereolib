import TetraStereo.Combinatorics.FourLawRepeat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Sort

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

open Rise

theorem cycle_bound {r : ℕ} (high : 3 ≤ r) (P : Fin r → ℕ)
    (big : ∀ i, 5 ≤ P i) (cop : ∀ i j, i ≠ j → (P i).Coprime (P j))
    (fits : (∏ i, P i) ∣ n) : r ≤ orderAt n := by
  let C := chart high P big cop
  letI : NeZero (∏ i, P i) := ⟨by have := C.room; omega⟩
  have d := divides fits
  have t := C.threshold (s := 2*((r+1)/2)) (even_two_mul _) (by omega) (by omega)
  have a := lower (complete_record.mp ((t.exactOrder (r-1)).mpr (by omega))) t.distinct
  omega

def largePrimes (n : ℕ) := n.primeFactors.filter (5 ≤ ·)

theorem primes_lower (h : 3 ≤ (largePrimes n).card) :
    (largePrimes n).card ≤ orderAt n := by
  let S := largePrimes n
  let P := S.orderEmbOfFin rfl
  have goodP (i : Fin S.card) : P i ∈ n.primeFactors ∧ 5 ≤ P i :=
    mem_filter.mp (S.orderEmbOfFin_mem rfl i)
  have hp (i : Fin S.card) : (P i).Prime := (Nat.mem_primeFactors.mp (goodP i).1).1
  refine cycle_bound h P (fun i => (goodP i).2)
    (fun i j ne => (Nat.coprime_primes (hp i) (hp j)).mpr (P.injective.ne ne)) ?_
  have f : ∏ i, P i = ∏ j ∈ S, j := by
    have z : univ.image P = S := S.image_orderEmbOfFin_univ rfl
    calc
      _ = ∏ i ∈ univ.image P, i := (prod_image P.injective.injOn (f := fun x => x)).symm
      _ = _ := congrArg (fun s : Finset ℕ => ∏ j ∈ s, j) z
  rw [f]
  exact dvd_trans (prod_dvd_prod_of_subset S n.primeFactors (fun i => i)
    (filter_subset _ _)) (Nat.prod_primeFactors_dvd n)

theorem omega_bound (n : ℕ) [NeZero n] : n.primeFactors.card ≤ orderAt n + 2 := by
  have sub : n.primeFactors ⊆ largePrimes n ∪ {2,3} := by
    intro p hp
    by_cases h : 5 ≤ p
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    have t := (Nat.mem_primeFactors.mp hp).1
    have a := t.two_le
    apply mem_union_right
    interval_cases p <;> simp
    exact (by decide : ¬ Nat.Prime 4) t
  have b := (card_le_card sub).trans (card_union_le _ _)
  rw [show ({2,3} : Finset ℕ).card = 2 by decide] at b
  by_cases big : 3 ≤ (largePrimes n).card
  · have := primes_lower big; omega
  by_cases hn : n = 1
  · subst n; simp
  let x : ZMod n → Bool := fun _ => false
  let y : ZMod n → Bool := fun i => decide (i = 0)
  have t : x ∉ views y := by
    intro e
    obtain ⟨a,d,g⟩ := has_view.mp e
    letI : Fact (1 < n) := ⟨by have := NeZero.pos n; omega⟩
    rcases g with g|g
    · obtain ⟨i,hi⟩ := (gridPerm a d).surjective 0
      change a + i * (d : ZMod n) = 0 at hi
      have z := congrFun g i
      simp [x,y,step,hi] at z
    obtain ⟨i,hi⟩ := (gridPerm a d).surjective 1
    change a + i * (d : ZMod n) = 1 at hi
    have z := congrFun g i
    simp [x,y,step,flip,hi] at z
  have e : scans 0 x = scans 0 y := by
    funext s
    have u := s.property.1
    have g : s.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [scans,g,scan,nil_prod]
  have := lower ((parity (by decide)).mpr e) t
  omega

assert_kernel_only primes_lower
assert_kernel_only omega_bound

end Law

end
end TetraStereo.Four

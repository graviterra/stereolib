import TetraStereo.Combinatorics.FourRiseMobile
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

structure Chart (r n : ℕ) where
  many : 3 ≤ r
  room : 4*r < n
  p : Fin r → ℕ
  large : ∀ i, 5 ≤ p i
  π : ∀ i, ZMod n →+* ZMod (p i)
  inj : ∀ {x y}, (∀ i, π i x = π i y) → x = y
  onto : ∀ v : (∀ i, ZMod (p i)), ∃ x, ∀ i, π i x = v i

variable {r n : ℕ}

theorem space (r : ℕ) : 4*r < 5^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega

def chart (h : 3 ≤ r) (P : Fin r → ℕ) (large : ∀ i, 5 ≤ P i)
    (cop : ∀ i j, i ≠ j → (P i).Coprime (P j)) :
    Chart r (∏ i, P i) := by
  let N := ∏ i, P i
  have room : 4*r < N := by
    have low : (∏ _i : Fin r, (5:ℕ)) ≤ N :=
      prod_le_prod' (fun i _ => large i)
    simp only [prod_const,card_univ,Fintype.card_fin] at low
    exact (space r).trans_le low
  letI : NeZero N := ⟨by omega⟩
  letI : ∀ i, NeZero (P i) := fun i => ⟨by have := large i;omega⟩
  let π := fun i => ZMod.castHom (show P i ∣ N from dvd_prod_of_mem P (mem_univ i)) (ZMod (P i))
  let f := fun x : ZMod N => fun i => π i x
  have sur : Function.Surjective f := by
    intro v
    obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset (fun i => (v i).val) P univ
      (fun i _ => NeZero.ne _) (fun i _ j _ => cop i j)
    refine ⟨↑a,?_⟩
    funext i
    change π i (↑a) = v i
    rw [map_natCast]
    apply ZMod.val_injective
    rw [ZMod.val_natCast]
    exact Eq.trans (ha i (mem_univ i)) (Nat.mod_eq_of_lt (v i).val_lt)
  have bij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨sur,by simp only [Fintype.card_pi,ZMod.card];rfl⟩
  refine ⟨h,room,P,large,π,fun e => bij.1 (funext e),?_⟩
  intro v
  obtain ⟨x,hx⟩ := sur v
  exact ⟨x,congrFun hx⟩

/-- No prime distribution hypothesis. -/
theorem arbitrarily_large (h : 3 ≤ r) (lower : ℕ) :
    ∃ N : ℕ, lower < N ∧ Nonempty (Chart r N) := by
  let P := fun i : Fin r => Nat.nth Nat.Prime (5+lower+i.val)
  have hp (i) : (P i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
  have mono := Nat.nth_strictMono Nat.infinite_setOf_prime
  have lo (i : Fin r) : 5+lower+i.val ≤ P i := mono.id_le _
  have a : Function.Injective P := fun i j e => Fin.ext (by
    have q : 5+lower+i.val = 5+lower+j.val := mono.injective e
    omega)
  have l (i : Fin r) : 5 ≤ P i := by have := lo i;omega
  let C := chart h P l (fun i j ne =>
    (Nat.coprime_primes (hp i) (hp j)).mpr (a.ne ne))
  let i : Fin r := ⟨0,by omega⟩
  have small : P i ≤ ∏ j, P j := Nat.le_of_dvd (by have := C.room; omega)
    (dvd_prod_of_mem P (mem_univ i))
  exact ⟨_,lt_of_lt_of_le (by have := lo i;omega) small,⟨C⟩⟩

assert_kernel_only arbitrarily_large

end Rise

end
end TetraStereo.Four

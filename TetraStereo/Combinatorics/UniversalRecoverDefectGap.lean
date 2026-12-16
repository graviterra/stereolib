import TetraStereo.KernelOnly
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-! # A gap in the cyclic mismatch count for any repeated word -/
namespace TetraStereo.Combinatorics.Universal.Recover.Defect

open Finset Function

variable {n p k : ℕ} {w v : ZMod n → Bool}

def Mixed (w : ZMod n → Bool) := ∃ i j, w i ≠ w j

theorem common_period (a : Periodic w (p : ZMod n)) (b : Periodic w (k : ZMod n)) :
    Periodic w (p.gcd k : ZMod n) := by
  induction p, k using Nat.gcd.induction with
  | H0 => simpa using b
  | H1 p k _ ih =>
    rw [Nat.gcd_rec]
    refine ih ?_ a
    have e : ((k % p : ℕ) : ZMod n) = (k : ZMod n) - ((k / p : ℕ) : ZMod n) * p := by
      rw [eq_sub_iff_add_eq,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div']
    rw [e]
    exact b.sub_period (a.nat_mul _)

theorem prime_period [NeZero n] (a : Periodic w (p : ZMod n)) (mix : Mixed w)
    (pr : p.Prime) : Periodic w (k : ZMod n) ↔ p ∣ k := by
  constructor
  · intro b
    by_contra h
    have g := common_period a b
    rw [(pr.coprime_iff_not_dvd.mpr h).gcd_eq_one,Nat.cast_one] at g
    have constant (x : ZMod n) : w x = w 0 := by
      obtain ⟨j,rfl⟩ := ZMod.natCast_zmod_surjective x
      simpa using g.nat_mul j 0
    obtain ⟨i,j,ne⟩ := mix
    exact ne ((constant i).trans (constant j).symm)
  rintro ⟨j,rfl⟩
  rw [Nat.cast_mul,mul_comm]
  exact a.nat_mul j

variable [NeZero n] {t : ZMod n}

def changes (w : ZMod n → Bool) (t : ZMod n) :=
  univ.filter fun i => w (i+t) ≠ w i

def mismatch (w : ZMod n → Bool) (t : ZMod n) := (changes w t).card

theorem zero_iff : mismatch w t = 0 ↔ Periodic w t := by
  simp [mismatch,changes,card_eq_zero,filter_eq_empty_iff,Periodic]

/-- Every nonperiod has a mismatch starting with each of the two colors. -/
private theorem both (bad : ¬ Periodic w t) (b : Bool) :
    ∃ i, w i = b ∧ w (i+t) ≠ w i := by
  by_contra! same
  let f := fun i : ZMod n => i + t
  let S := univ.filter (fun i => w i = b)
  have sub : S.image f ⊆ S := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have q := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,(same _ q).trans q⟩
  have eq : S.image f = S :=
    eq_of_subset_of_card_le sub (card_image_of_injective S (show Injective f from
      fun _ _ e => add_right_cancel e)).ge
  apply bad
  intro i
  by_cases h : w i = b
  · exact same i h
  have e : w (i+t) ≠ b := by
    intro a
    have r : i+t ∈ S.image f := by rw [eq]; exact mem_filter.mpr ⟨mem_univ _,a⟩
    obtain ⟨j,hj,u⟩ := mem_image.mp r
    have : j = i := add_right_cancel u
    exact h (this ▸ (mem_filter.mp hj).2)
  cases b <;> cases g : w i <;> cases l : w (i+t) <;> simp_all

/-- A mismatch of each color repeats n/p times at distinct sites. -/
theorem gap (hd : p ∣ n) (a : Periodic w (p : ZMod n)) (bad : ¬ Periodic w t) :
    2 * (n / p) ≤ mismatch w t := by
  choose i hi ne using both bad
  let shift (j : Fin (n / p)) := ((j.val * p : ℕ) : ZMod n)
  have repeats (l : ZMod n) (j : Fin (n/p)) : w (l + shift j) = w l := by
    unfold shift
    rw [Nat.cast_mul]
    exact a.nat_mul _ _
  let hit : Bool × Fin (n/p) → ↥(changes w t) := fun z =>
    ⟨i z.1 + shift z.2,mem_filter.mpr ⟨mem_univ _,by
      rw [add_right_comm,repeats,repeats]
      exact ne _⟩⟩
  have pos := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have value (j : Fin (n/p)) : (shift j).val = j.val * p := by
    have small := Nat.mul_lt_mul_of_pos_right j.isLt pos
    rw [Nat.div_mul_cancel hd] at small
    exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt small)
  have inj : Injective hit := by
    rintro ⟨b,j⟩ ⟨c,l⟩ eq
    have e : i b + shift j = i c + shift l := congrArg Subtype.val eq
    have f := congrArg w e
    rw [repeats,repeats,hi,hi] at f
    subst c
    have u := congrArg ZMod.val (add_left_cancel e)
    rw [value,value] at u
    exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_right pos u))
  simpa [mismatch] using Fintype.card_le_of_injective hit inj

assert_kernel_only common_period
assert_kernel_only prime_period
assert_kernel_only zero_iff
assert_kernel_only gap
end TetraStereo.Combinatorics.Universal.Recover.Defect

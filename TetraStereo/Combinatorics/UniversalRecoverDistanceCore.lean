import TetraStereo.KernelOnly
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod

/-!
# Hamming separation of nonconstant coprime periods

An n-site reading consists of sites 0 through n−1. Positions are registered.
The Chinese remainder theorem counts every ordered residue pair once in a
full block of length p*q. No primality assumption is needed in this module.
-/

namespace TetraStereo.Combinatorics.Universal.Recover
open Finset

def mismatch (n : ℕ) (x y : ℕ → Bool) : ℕ :=
  ((range n).filter fun i => x i ≠ y i).card

def weight (p : ℕ) (x : ℕ → Bool) : ℕ :=
  ((range p).filter fun i => x i = true).card

def Word (p : ℕ) (x : ℕ → Bool) : Prop :=
  (∀ i, x i = x (i % p)) ∧ 0 < weight p x ∧ weight p x < p

variable {p q n : ℕ} {x y z : ℕ → Bool}

theorem mismatch_comm (n : ℕ) (x y : ℕ → Bool) : mismatch n x y = mismatch n y x := by
  simp only [mismatch,ne_comm (a := x _)]

theorem mismatch_triangle (n : ℕ) (x y z : ℕ → Bool) :
    mismatch n x z ≤ mismatch n x y + mismatch n y z := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  by_cases h : x i = y i
  · exact mem_union_right _ (mem_filter.mpr ⟨a,h ▸ b⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨a,h⟩)

theorem Word.large (h : Word p x) : 2 ≤ p := by
  obtain ⟨_,a,b⟩ := h
  omega

theorem Word.shift (h : Word p x) {d : ℕ} (hd : p ∣ d) (i : ℕ) : x (i+d) = x i := by
  rw [h.1 (i+d),Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]
  exact (h.1 i).symm

theorem mismatch_repeat (hx : Word p x) (hy : Word q y)
    (hp : p ∣ n) (hq : q ∣ n) (k : ℕ) :
    mismatch (k*n) x y = k * mismatch n x y := by
  simp only [mismatch,← Nat.count_eq_card_filter_range]
  induction k with
  | zero => simp
  | succ k ih => simp only [Nat.succ_mul,Nat.count_add',hx.shift hp,hy.shift hq,ih]

private theorem count_pairs (cop : p.Coprime q) (hx : Word p x) (hy : Word q y)
    (u v : Bool) :
    ((range (p*q)).filter fun i => x i = u ∧ y i = v).card =
    ((range p).filter fun i => x i = u).card * ((range q).filter fun j => y j = v).card := by
  have hp : 0 < p := lt_of_lt_of_le (by decide : 0 < 2) hx.large
  have hq : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) hy.large
  rw [← card_product]
  refine card_bij (fun i _ => (i%p,i%q)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨_,a,b⟩ := mem_filter.mp hi
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hp),(hx.1 i).symm.trans a⟩,
       mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hq),(hy.1 i).symm.trans b⟩⟩
  · intro i hi j hj h
    have e : i % (p*q) = j % (p*q) := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] at e
  rintro ⟨i,j⟩ h
  obtain ⟨a,b⟩ := mem_product.mp h
  obtain ⟨lt,u1⟩ := mem_filter.mp a
  obtain ⟨gt,v1⟩ := mem_filter.mp b
  let c := Nat.chineseRemainder cop i j
  have l : c.val % p = i := Eq.trans c.property.1 (Nat.mod_eq_of_lt (mem_range.mp lt))
  have r : c.val % q = j := Eq.trans c.property.2 (Nat.mod_eq_of_lt (mem_range.mp gt))
  refine ⟨c.val,mem_filter.mpr ⟨mem_range.mpr
    (Nat.chineseRemainder_lt_mul cop i j hp.ne' hq.ne'),?_,?_⟩,Prod.ext l r⟩
  · rw [hx.1 c.val,l]; exact u1
  rw [hy.1 c.val,r]; exact v1

private theorem zeros (p : ℕ) (x : ℕ → Bool) :
    ((range p).filter fun i => x i = false).card = p - weight p x := by
  have h := card_filter_add_card_filter_not (s := range p) (fun i => x i = true)
  simp only [Bool.not_eq_true,card_range] at h
  unfold weight
  omega

theorem block_mismatch (cop : p.Coprime q) (hx : Word p x) (hy : Word q y) :
    mismatch (p*q) x y =
      weight p x * (q-weight q y) + (p-weight p x) * weight q y := by
  let A := (range (p*q)).filter fun i => x i = true ∧ y i = false
  let B := (range (p*q)).filter fun i => x i = false ∧ y i = true
  have e : (range (p*q)).filter (fun i => x i ≠ y i) = A ∪ B := by
    ext i
    cases a : x i <;> cases b : y i <;> simp [A,B,a,b]
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro i h k
    have eq := (mem_filter.mp h).2.1.symm.trans (mem_filter.mp k).2.1
    contradiction
  rw [mismatch,e,card_union_of_disjoint dis]
  unfold A B
  rw [count_pairs cop hx hy,count_pairs cop hx hy,zeros,zeros]
  rfl

theorem distance_formula (cop : p.Coprime q) (hp : p ∣ n) (hq : q ∣ n)
    (hx : Word p x) (hy : Word q y) :
    mismatch n x y = n / (p*q) *
      (weight p x * (q-weight q y) + (p-weight p x) * weight q y) := by
  have b := mismatch_repeat hx hy (dvd_mul_right p q) (dvd_mul_left q p) (n / (p*q))
  rwa [Nat.div_mul_cancel (cop.mul_dvd_of_dvd_of_dvd hp hq),block_mismatch cop hx hy] at b

assert_kernel_only mismatch_comm
assert_kernel_only mismatch_triangle
assert_kernel_only Word.large
assert_kernel_only Word.shift
assert_kernel_only mismatch_repeat
assert_kernel_only block_mismatch
assert_kernel_only distance_formula
end TetraStereo.Combinatorics.Universal.Recover

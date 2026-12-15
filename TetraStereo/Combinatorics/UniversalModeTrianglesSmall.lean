import TetraStereo.Combinatorics.UniversalModeTrianglesParity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Logarithmic arity suffices for binary patterns up to complement

At the first support on which the counts differ, every bin differs
by the same nonzero magnitude. All bins together have mass twice
the group order on each side. Hence a distinguishing all-equal
support can be chosen of even size k with 2^k ≤ 4·|I|.
The bound is on test arity, independent of the number of tests.
-/
namespace TetraStereo.Combinatorics.Universal.Mode.Necklace

variable {I J : Type} [AddCommGroup I] [Fintype I] [Fintype J]

theorem bin_sum [DecidableEq J] (s : I → Bool) (r : J → I) :
    ∑ x, bin s r x = 2 * Fintype.card I := by
  let e : (J → Bool) ≃ (J → Bool) := ⟨opposite,opposite,opposite_twice,opposite_twice⟩
  have q : (∑ x, count s r (opposite x)) = ∑ x, count s r x := Equiv.sum_comp e (count s r)
  have total : (∑ x, count s r x) = Fintype.card I := by
    unfold count
    rw [Finset.sum_comm]
    simp
  simp only [bin,Finset.sum_add_distrib,q,total,two_mul]

variable {s t : I → Bool} {r : J → I}

theorem AgreeBelow.mass [DecidableEq J] (h : AgreeBelow s t r) :
    2 ^ Fintype.card J * (delta s t r (fun _ => false)).natAbs ≤ 4 * Fintype.card I := by
  have bound (x : J → Bool) : (delta s t r (fun _ => false)).natAbs ≤ bin s r x + bin t r x := by
    have g := h.parity x
    rw [neg_one_pow_eq_ite] at g
    split at g <;> simp only [one_mul,neg_one_mul,delta] at g <;> unfold delta <;> omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  rw [Finset.sum_add_distrib,bin_sum,bin_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_bool,smul_eq_mul] at total
  omega

theorem AgreeBelow.bound [DecidableEq J] (h : AgreeBelow s t r)
    (ne : bin s r (fun _ => false) ≠ bin t r (fun _ => false)) :
    2 ^ Fintype.card J ≤ 4 * Fintype.card I := by
  have lo : 1 ≤ (delta s t r (fun _ => false)).natAbs := by unfold delta; omega
  exact le_trans (Nat.le_mul_of_pos_right _ lo) h.mass

def SmallTests (s t : I → Bool) : Prop :=
  ∀ {K : Type} [Fintype K] (a : K → I), Function.Injective a →
    Even (Fintype.card K) → 2 ^ Fintype.card K ≤ 4 * Fintype.card I →
    bin s a (fun _ => false) = bin t a (fun _ => false)

theorem SmallTests.all (h : SmallTests s t) (r : J → I) (inj : Function.Injective r) :
    ∀ x, bin s r x = bin t r x := by
  classical
  suffices aux : ∀ n : ℕ, ∀ {K : Type} [Fintype K] (a : K → I), Fintype.card K < n →
      Function.Injective a → ∀ x, bin s a x = bin t a x from
    aux (Fintype.card J + 1) r (Nat.lt_succ_self _) inj
  intro n
  induction n with
  | zero => intro K _ a hn; omega
  | succ n ih =>
    intro K _ a hn ha
    have low : AgreeBelow s t a := by
      intro j
      have size : Fintype.card {k // k ≠ j} < Fintype.card K :=
        Fintype.card_subtype_lt (x := j) (by simp)
      exact ih (erase j a) (by omega) (ha.comp Subtype.val_injective)
    rcases Nat.even_or_odd (Fintype.card K) with even | odd
    · apply low.all_iff.mpr
      by_contra ne
      exact ne (h a ha even (low.bound ne))
    exact low.odd odd

def Equivalent (s t : I → Bool) := ∃ i : I, t = read s id i ∨ t = opposite (read s id i)

private theorem count_opposite (s : I → Bool) (r : J → I) (x : J → Bool) :
    count (opposite s) r x = count s r (opposite x) := by
  have flip (p : J → Bool) : opposite p = x ↔ p = opposite x := by
    constructor
    · rintro rfl; exact (opposite_twice p).symm
    rintro rfl; exact opposite_twice x
  change (∑ i, if opposite (read s r i) = x then 1 else 0) = _
  simp only [count,flip]

private theorem count_shift (s : I → Bool) (i : I) (r : J → I) (x : J → Bool) :
    count (read s id i) r x = count s r x := by
  have shifted (j : I) : read (read s id i) r j = read s r (i+j) := by
    funext k
    simp [read,add_assoc]
  simp only [count,shifted]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j => if read s r j = x then 1 else 0)

theorem Equivalent.all (h : Equivalent s t) (r : J → I) (x : J → Bool) :
    bin s r x = bin t r x := by
  obtain ⟨i,rfl | rfl⟩ := h
  · simp only [bin,count_shift]
  simp only [bin,count_opposite,count_shift,opposite_twice,add_comm]

theorem equivalent_iff_small : Equivalent s t ↔ SmallTests s t := by
  refine ⟨fun h _ _ a _ _ _ => h.all a _,fun h => ?_⟩
  have g := h.all id Function.injective_id t
  have positive : 1 ≤ count t id t := by
    unfold count
    have self : read t id 0 = t := by funext i; simp [read]
    have lo := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => if read t id i = t then 1 else 0) (fun i _ => Nat.zero_le _) (Finset.mem_univ 0)
    simpa only [self,↓reduceIte] using lo
  by_contra no
  have first (i : I) : read s id i ≠ t := fun e => no ⟨i,Or.inl e.symm⟩
  have second (i : I) : read s id i ≠ opposite t := by
    intro e
    exact no ⟨i,Or.inr (by rw [e,opposite_twice])⟩
  have zero : bin s id t = 0 := by simp [bin,count,first,second]
  rw [zero,bin] at g
  omega

assert_kernel_only bin_sum
assert_kernel_only AgreeBelow.mass
assert_kernel_only AgreeBelow.bound
assert_kernel_only SmallTests.all
assert_kernel_only Equivalent.all
assert_kernel_only equivalent_iff_small
end TetraStereo.Combinatorics.Universal.Mode.Necklace

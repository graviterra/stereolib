import TetraStereo.Combinatorics.UniversalRecoverDistanceCore

/-!
# Exact Hamming distance and correction radius for two coprime blocks

No prior on the phase or the upward count is required. The minimum is
attained by one upward residue in each block. Overlapping Hamming balls
are constructed by splitting the differing positions between two reports.
-/

namespace TetraStereo.Combinatorics.Universal.Recover
open Finset

variable {p q n a b e f : ℕ} {x y : ℕ → Bool}

private theorem rectangle (ha : 0 < a) (hb : 0 < b) : a + b ≤ a*b + 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

def gap (n p q : ℕ) := n / (p*q) * (p+q-2)

theorem lower_gap (cop : p.Coprime q) (hp : p ∣ n) (hq : q ∣ n)
    (hx : Word p x) (hy : Word q y) : gap n p q ≤ mismatch n x y := by
  rw [distance_formula cop hp hq hx hy,gap]
  apply Nat.mul_le_mul_left
  have l := rectangle hx.2.1 (Nat.sub_pos_of_lt hy.2.2)
  have r := rectangle (Nat.sub_pos_of_lt hx.2.2) hy.2.1
  omega

def pulse (p i : ℕ) : Bool := decide (i % p = 0)

theorem weight_pulse (h : 2 ≤ p) : weight p (pulse p) = 1 := by
  have e : (range p).filter (fun i => pulse p i = true) = {0} := by
    ext i
    rw [mem_filter,mem_range,mem_singleton,pulse,decide_eq_true_eq]
    constructor
    · rintro ⟨lt,b⟩
      rwa [Nat.mod_eq_of_lt lt] at b
    rintro rfl
    exact ⟨by omega,Nat.zero_mod _⟩
  rw [weight,e,card_singleton]

theorem word_pulse (h : 2 ≤ p) : Word p (pulse p) := by
  simp only [Word,pulse, Nat.mod_mod,forall_const,true_and,weight_pulse h]
  omega

theorem pulse_gap (cop : p.Coprime q) (hp : p ∣ n) (hq : q ∣ n)
    (lp : 2 ≤ p) (lq : 2 ≤ q) : mismatch n (pulse p) (pulse q) = gap n p q := by
  rw [distance_formula cop hp hq (word_pulse lp) (word_pulse lq),
    weight_pulse lp,weight_pulse lq,one_mul,mul_one,gap]
  congr 1
  omega

theorem minimum_gap (cop : p.Coprime q) (hp : p ∣ n) (hq : q ∣ n)
    (lp : 2 ≤ p) (lq : 2 ≤ q) :
    IsLeast {d : ℕ | ∃ x y, Word p x ∧ Word q y ∧ mismatch n x y = d} (gap n p q) := by
  refine ⟨⟨_,_,word_pulse lp,word_pulse lq,pulse_gap cop hp hq lp lq⟩,?_⟩
  rintro _ ⟨x,y,hx,hy,rfl⟩
  exact lower_gap cop hp hq hx hy

/-- The same recorded word can be obtained under two error budgets
precisely when their sum reaches the Hamming distance. -/
theorem overlap_iff (x y : ℕ → Bool) (n e f : ℕ) :
    (∃ z, mismatch n x z ≤ e ∧ mismatch n y z ≤ f) ↔ mismatch n x y ≤ e+f := by
  constructor
  · rintro ⟨z,a,b⟩
    rw [mismatch_comm n y z] at b
    exact (mismatch_triangle n x z y).trans (Nat.add_le_add a b)
  intro h
  let s := (range n).filter fun i => x i ≠ y i
  change s.card ≤ e+f at h
  obtain ⟨t,sub,size⟩ := exists_subset_card_eq (min_le_right e s.card)
  let z := fun i => if i ∈ t then y i else x i
  have left : (range n).filter (fun i => x i ≠ z i) = t := by
    ext i
    by_cases a : i ∈ t
    · have b := mem_filter.mp (sub a)
      simp [z,b.1,b.2,a]
    simp [z,a]
  have right : (range n).filter (fun i => y i ≠ z i) = s \ t := by
    ext i
    by_cases a : i ∈ t <;> simp [s,z,a,ne_comm]
  refine ⟨z,?_,?_⟩
  · rw [mismatch,left,size]
    exact min_le_left _ _
  rw [mismatch,right,card_sdiff_of_subset sub,size]
  omega

theorem ambiguity_iff (cop : p.Coprime q) (hp : p ∣ n) (hq : q ∣ n)
    (lp : 2 ≤ p) (lq : 2 ≤ q) (e f : ℕ) :
    (∃ x y z, Word p x ∧ Word q y ∧ mismatch n x z ≤ e ∧ mismatch n y z ≤ f) ↔
      gap n p q ≤ e+f := by
  constructor
  · rintro ⟨x,y,z,hx,hy,l,r⟩
    exact (lower_gap cop hp hq hx hy).trans ((overlap_iff x y n e f).mp ⟨z,l,r⟩)
  intro b
  obtain ⟨z,l,r⟩ := (overlap_iff (pulse p) (pulse q) n e f).mpr
    ((pulse_gap cop hp hq lp lq).le.trans b)
  exact ⟨_,_,z,word_pulse lp,word_pulse lq,l,r⟩

assert_kernel_only lower_gap
assert_kernel_only weight_pulse
assert_kernel_only word_pulse
assert_kernel_only pulse_gap
assert_kernel_only minimum_gap
assert_kernel_only overlap_iff
assert_kernel_only ambiguity_iff
end TetraStereo.Combinatorics.Universal.Recover

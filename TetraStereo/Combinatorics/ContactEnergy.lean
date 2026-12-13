import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Energy of integer sums of binary polynomial phases

Assign weight one to a binary linear form and weight minus t to a
factor of two. Every degree-t phase has weight at most zero, and each
finite difference lowers weight by one. This bounds the support of the
first nonzero bit of an integer sum, even with arbitrary cancellation.
-/

namespace TetraStereo.Combinatorics.ContactEnergy

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] {t : ℕ} {d : ℤ} {f : G → ℤ}

def bit (x : ZMod 2) : ℤ := if x = 0 then 0 else 1

/-- Upper bounds on weighted degree. The indices are integers because
a high power of two may lower the weight below zero. -/
inductive Weight (t : ℕ) : ℤ → (G → ℤ) → Prop
  | zero {d} : Weight t d (fun _ => 0)
  | const (a : ℤ) : Weight t 0 (fun _ => a)
  | linear (l : G →+ ZMod 2) : Weight t 1 (fun x => bit (l x))
  | add {d f g} : Weight t d f → Weight t d g → Weight t d (fun x => f x + g x)
  | neg {d f} : Weight t d f → Weight t d (fun x => -f x)
  | mul {d e f g} : Weight t d f → Weight t e g → Weight t (d+e) (fun x => f x * g x)
  | twice {d f} : Weight t d f → Weight t (d-t) (fun x => 2 * f x)
  | raise {d e f} : Weight t d f → d ≤ e → Weight t e f

private theorem bit_add (x y : ZMod 2) :
    bit (x+y) - bit x = bit y * (1 + -(2 * bit x)) := by
  have cases₂ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases cases₂ x with rfl | rfl <;> rcases cases₂ y with rfl | rfl <;> decide

theorem difference (ht : 0 < t) (h : Weight t d f) (u : G) :
    Weight t (d-1) (fun x => f (x+u) - f x) := by
  induction h with
  | zero => simp only [sub_self]; exact .zero
  | const a => simp only [sub_self]; exact .zero
  | linear l =>
    simp only [map_add,bit_add]
    exact ((Weight.const (bit (l u))).mul
      ((Weight.const 1).add ((Weight.linear l).twice.neg.raise (by omega)))).raise (by omega)
  | @add d f g _ _ ih jh =>
    convert ih.add jh using 1
    funext x
    ring
  | neg _ ih =>
    convert ih.neg using 1
    funext x
    ring
  | @mul d e f g hf hg ih jh =>
    have p : Weight t (d+e-1) _ := (ih.mul hg).raise (by omega)
    have q : Weight t (d+e-1) _ := (hf.mul jh).raise (by omega)
    have r : Weight t (d+e-1) _ := (ih.mul jh).raise (by omega)
    convert (p.add q).add r using 1
    funext x
    ring
  | @twice d f _ ih =>
    convert ih.twice.raise (show _ ≤ d - t - 1 by omega) using 1
    funext x
    ring
  | raise _ le ih => exact ih.raise (by omega)

/-- A point of evaluation can have nonzero value only in a permitted
2-adic order. It is enough to exhibit a divisor of that order. -/
theorem divisor (h : Weight t d f) (x : G) :
    f x = 0 ∨ ∃ n : ℕ, (2 : ℤ)^n ∣ f x ∧ 0 ≤ d + (t : ℤ) * n := by
  induction h with
  | zero => exact .inl rfl
  | const a => exact .inr ⟨0,by simp,by simp⟩
  | linear l => exact .inr ⟨0,by simp,by simp⟩
  | @add d f g _ _ ih jh =>
    rcases ih with z | ⟨n,hn,p⟩
    · simpa only [z,zero_add] using jh
    rcases jh with z | ⟨m,hm,q⟩
    · exact .inr ⟨n,by simpa only [z,add_zero] using hn,p⟩
    rcases le_total n m with le | le
    · exact .inr ⟨n,dvd_add hn ((pow_dvd_pow _ le).trans hm),p⟩
    · exact .inr ⟨m,dvd_add ((pow_dvd_pow _ le).trans hn) hm,q⟩
  | neg _ ih =>
    rcases ih with z | ⟨n,hn,p⟩
    · exact .inl (by simp [z])
    exact .inr ⟨n,dvd_neg.mpr hn,p⟩
  | mul _ _ ih jh =>
    rcases ih with z | ⟨n,hn,p⟩
    · exact .inl (by simp [z])
    rcases jh with z | ⟨m,hm,q⟩
    · exact .inl (by simp [z])
    exact .inr ⟨n+m,by rw [pow_add]; exact mul_dvd_mul hn hm,
      by rw [Nat.cast_add,mul_add]; omega⟩
  | twice _ ih =>
    rcases ih with z | ⟨n,hn,p⟩
    · exact .inl (by simp [z])
    exact .inr ⟨n+1,by rw [pow_succ']; exact mul_dvd_mul dvd_rfl hn,
      by rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]; omega⟩
  | raise _ le ih =>
    rcases ih with z | ⟨n,hn,p⟩
    · exact .inl z
    exact .inr ⟨n,hn,by omega⟩

theorem vanishes (h : Weight t d f) (j : ℕ) (low : d + (t : ℤ) * j < 0) (x : G) :
    (2 : ℤ)^(j+1) ∣ f x := by
  rcases divisor h x with z | ⟨n,hn,p⟩
  · rw [z]; exact dvd_zero _
  have le : j+1 ≤ n := by
    by_contra! short
    have lt : (t : ℤ) * n ≤ t * (j : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  exact (pow_dvd_pow _ le).trans hn

/-- A binary polynomial in additive forms, including the empty
monomial for the constant term. -/
abbrev Poly (G : Type*) [AddCommGroup G] := List (List (G →+ ZMod 2))

def evaluate (Q : Poly G) (x : G) : ZMod 2 :=
  (Q.map (fun m => (m.map (fun l => l x)).prod)).sum

def phase (x : ZMod 2) : ℤ := 1 + -(2 * bit x)

private theorem phase_add (x y : ZMod 2) : phase (x+y) = phase x * phase y := by
  have cases₂ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases cases₂ x with rfl | rfl <;> rcases cases₂ y with rfl | rfl <;> decide

private theorem bit_mul (x y : ZMod 2) : bit (x*y) = bit x * bit y := by
  have cases₂ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases cases₂ x with rfl | rfl <;> rcases cases₂ y with rfl | rfl <;> decide

private theorem monomial (m : List (G →+ ZMod 2)) :
    Weight t m.length (fun x => bit (m.map (fun l => l x)).prod) := by
  induction m with
  | nil => simpa [bit] using (Weight.const (G := G) (t := t) 1)
  | cons l m ih =>
    simp only [List.map_cons,List.prod_cons,bit_mul]
    exact ((Weight.linear l).mul ih).raise (by simp; omega)

theorem phase_weight (Q : Poly G) (deg : ∀ m ∈ Q, m.length ≤ t) :
    Weight t 0 (fun x => phase (evaluate Q x)) := by
  induction Q with
  | nil => simpa [evaluate,phase,bit] using (Weight.const (G := G) (t := t) 1)
  | cons m Q ih =>
    have h := deg m (by simp)
    have rest := ih (fun n hn => deg n (by simp [hn]))
    have p : Weight t 0 (fun x => phase (m.map (fun l => l x)).prod) :=
      (Weight.const 1).add ((monomial m).twice.neg.raise (by omega))
    simp only [evaluate,List.map_cons,List.sum_cons,phase_add]
    exact (p.mul rest).raise (by omega)

variable {I : Type*} [Fintype I]

def total (a : I → ℤ) (Q : I → Poly G) (x : G) :=
  ∑ i, a i * phase (evaluate (Q i) x)

theorem total_weight (a : I → ℤ) (Q : I → Poly G) (deg : ∀ i, ∀ m ∈ Q i, m.length ≤ t) :
    Weight t 0 (total a Q) := by
  unfold total
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (((Weight.const (a i)).mul (phase_weight (Q i) (deg i))).raise (by omega)).add ih

variable [Fintype G]

def hits (f : G → ℤ) (j : ℕ) := univ.filter (fun x => ¬ (2 : ℤ)^(j+1) ∣ f x)

private theorem hits_diff (f : G → ℤ) (j : ℕ) (u : G) :
    (hits (fun x => f (x+u) - f x) j).card ≤ 2 * (hits f j).card := by
  let p (z : ℤ) : ℕ := if ¬ (2 : ℤ)^(j+1) ∣ z then 1 else 0
  have shift : (∑ x, p (f (x+u))) = ∑ x, p (f x) :=
    Fintype.sum_equiv (Equiv.addRight u) _ (fun x => p (f x)) fun _ => rfl
  have le (x : G) (_ : x ∈ univ) : p (f (x+u) - f x) ≤ p (f (x+u)) + p (f x) := by
    unfold p
    split_ifs with a b c <;> try omega
    exact (a (dvd_sub (by tauto) (by tauto))).elim
  have s := sum_le_sum le
  rw [sum_add_distrib,shift,← two_mul] at s
  simpa only [p,← card_filter,hits] using s

/-- The set of values surviving modulo 2^(j+1) is either empty
or occupies at least 2^(-k) of the group for k ≥ d+t*j. -/
theorem survive (ht : 0 < t) (h : Weight t d f) (j k : ℕ) (le : d + (t : ℤ)*j ≤ k)
    (some : ∃ x, ¬ (2 : ℤ)^(j+1) ∣ f x) : Fintype.card G ≤ 2^k * (hits f j).card := by
  induction k generalizing d f with
  | zero =>
    obtain ⟨x,hx⟩ := some
    have full : hits f j = univ := by
      apply eq_univ_of_forall
      intro y
      apply mem_filter.mpr
      refine ⟨mem_univ _,fun hy => hx ?_⟩
      have l := vanishes (difference ht h (y-x)) j (by omega) x
      rw [add_sub_cancel] at l
      simpa using dvd_sub hy l
    simp [full]
  | succ k ih =>
    by_cases ex : ∃ y, (2 : ℤ)^(j+1) ∣ f y
    · obtain ⟨x,hx⟩ := some
      obtain ⟨y,hy⟩ := ex
      have sm : ∃ z, ¬ (2 : ℤ)^(j+1) ∣ f (z + (y-x)) - f z := by
        refine ⟨x,fun bad => hx ?_⟩
        rw [add_sub_cancel] at bad
        simpa using dvd_sub hy bad
      apply (ih (difference ht h (y-x)) (by omega) sm).trans
      rw [pow_succ,mul_assoc]
      exact Nat.mul_le_mul_left _ (hits_diff f j (y-x))
    · push Not at ex
      have full : hits f j = univ :=
        eq_univ_of_forall fun y => mem_filter.mpr ⟨mem_univ _,ex y⟩
      rw [full,card_univ]
      exact Nat.le_mul_of_pos_left _ (by positivity)

/-- A common valuation, attained at one or more arguments. -/
def Order (f : G → ℤ) (j : ℕ) :=
  (∀ x, (2 : ℤ)^j ∣ f x) ∧ ∃ x, ¬ (2 : ℤ)^(j+1) ∣ f x

omit [AddCommGroup G] [Fintype G] in
theorem has_order (nz : ∃ x, f x ≠ 0) : ∃ j, Order f j := by
  obtain ⟨x,nx⟩ := nz
  have ex : ∃ i : ℕ, ∃ y, ¬ (2 : ℤ)^(i+1) ∣ f y := by
    refine ⟨(f x).natAbs,x,fun dv => ?_⟩
    have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr nx) (Int.natAbs_dvd_natAbs.mpr dv)
    rw [Int.natAbs_pow] at bound
    change 2^((f x).natAbs+1) ≤ (f x).natAbs at bound
    have := ((f x).natAbs+1).lt_two_pow_self
    omega
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  intro y
  generalize e : Nat.find ex = n
  cases n with
  | zero => simp
  | succ m =>
    by_contra bad
    exact Nat.find_min ex (show m < Nat.find ex by omega) ⟨y,bad⟩

def support (f : G → ℤ) := univ.filter (fun x => f x ≠ 0)

omit [AddCommGroup G] in
theorem energy_bound {j : ℕ} (ord : Order f j) :
    (4 : ℤ)^j * (support f).card ≤ ∑ x, (f x)^2 := by
  have low (x : G) (_ : x ∈ support f) : (4 : ℤ)^j ≤ f x ^ 2 := by
    rename_i hx
    have nx := (mem_filter.mp hx).2
    obtain ⟨z,hz⟩ := ord.1 x
    have ne : z ≠ 0 := fun e => nx (by rw [hz,e,mul_zero])
    have one : 1 ≤ z^2 := (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs ne)
    rw [hz,mul_pow,← pow_mul,mul_comm j, pow_mul]
    exact le_mul_of_one_le_right (by positivity) one
  have h := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun x _ _ => sq_nonneg (f x)))

theorem support_bound (ht : 0 < t) (h : Weight t 0 f) {j : ℕ} (ord : Order f j) :
    Fintype.card G ≤ 2^(t*j) * (support f).card := by
  apply (survive ht h j (t*j) (by simp) ord.2).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hx).2 (by rw [e]; exact dvd_zero _)⟩

/-- The two inequalities use the same order j, selected after summing
the phases with their integer coefficients. -/
theorem phase_bounds (a : I → ℤ) (Q : I → Poly G)
    (deg : ∀ i, ∀ m ∈ Q i, m.length ≤ t) (nz : ∃ x, total a Q x ≠ 0) :
    ∃ j, Order (total a Q) j ∧
      (4 : ℤ)^j * (support (total a Q)).card ≤ ∑ x, (total a Q x)^2 ∧
      Fintype.card G ≤ 2^(t*j) * (support (total a Q)).card := by
  obtain ⟨j,ord⟩ := has_order nz
  refine ⟨j,ord,energy_bound ord,?_⟩
  by_cases ht : 0 < t
  · exact support_bound ht (total_weight a Q deg) ord
  obtain ⟨u,hu⟩ := nz
  have const (x : G) : total a Q x = total a Q u := by
    apply sum_congr rfl
    intro i _
    have eq : evaluate (Q i) x = evaluate (Q i) u := by
      unfold evaluate
      apply congrArg List.sum
      apply List.map_congr_left
      intro m hm
      have emp : m = [] := List.length_eq_zero_iff.mp (by have := deg i m hm; omega)
      simp [emp]
    rw [eq]
  have all : support (total a Q) = univ := eq_univ_of_forall fun x =>
    mem_filter.mpr ⟨mem_univ _,by rw [const x]; exact hu⟩
  simp [all,show t = 0 by omega]

theorem quadratic_energy (a : I → ℤ) (Q : I → Poly G)
    (deg : ∀ i, ∀ m ∈ Q i, m.length ≤ 2) (nz : ∃ x, total a Q x ≠ 0) :
    (Fintype.card G : ℤ) ≤ ∑ x, (total a Q x)^2 := by
  obtain ⟨j,_,low,large⟩ := phase_bounds a Q deg nz
  rw [pow_mul] at large
  apply le_trans _ low
  exact_mod_cast large

/-- In k binary variables every nonzero integer combination of
quadratic phases has mean square at least one. -/
theorem cube_energy {k : ℕ} (a : I → ℤ) (Q : I → Poly (Fin k → ZMod 2))
    (deg : ∀ i, ∀ m ∈ Q i, m.length ≤ 2) (nz : ∃ x, total a Q x ≠ 0) :
    (2 : ℤ)^k ≤ ∑ x, (total a Q x)^2 := by
  simpa [Fintype.card_fun,ZMod.card] using quadratic_energy a Q deg nz

assert_kernel_only TetraStereo.Combinatorics.ContactEnergy.difference
assert_kernel_only TetraStereo.Combinatorics.ContactEnergy.divisor
assert_kernel_only TetraStereo.Combinatorics.ContactEnergy.vanishes
assert_kernel_only TetraStereo.Combinatorics.ContactEnergy.phase_weight
assert_kernel_only TetraStereo.Combinatorics.ContactEnergy.total_weight
assert_kernel_only TetraStereo.Combinatorics.ContactEnergy.survive
assert_kernel_only TetraStereo.Combinatorics.ContactEnergy.has_order
assert_kernel_only TetraStereo.Combinatorics.ContactEnergy.energy_bound
assert_kernel_only TetraStereo.Combinatorics.ContactEnergy.support_bound
assert_kernel_only TetraStereo.Combinatorics.ContactEnergy.phase_bounds
assert_kernel_only TetraStereo.Combinatorics.ContactEnergy.quadratic_energy
assert_kernel_only TetraStereo.Combinatorics.ContactEnergy.cube_energy

end TetraStereo.Combinatorics.ContactEnergy

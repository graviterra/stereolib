import TetraStereo.Combinatorics.UniversalRecoverFibers
import TetraStereo.Combinatorics.FourBase

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

open Combinatorics.Universal.Recover.Intrinsic
variable {n : ℕ} [NeZero n]

/-- Restrict a uniform sum to the units by removing unions of proper subgroups.
The input sums include *all* steps, even zero and nonunits. -/
theorem sieve (F : ZMod n → ℝ) (scaled : ∀ r, ∑ d, F (r*d) = 0) :
    ∑ d ∈ univ.filter (fun d : ZMod n => d.val.Coprime n), F d = 0 := by
  classical
  have base (g : ℕ) (gn : g ∣ n) :
      ∑ d ∈ univ.filter (fun d : ZMod n => g ∣ d.val), F d = 0 := by
    have pos := Nat.pos_of_dvd_of_pos gn (NeZero.pos n)
    apply mul_left_cancel₀ (show (g:ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    rw [← scaled g, ← sum_fiberwise' univ (fun d : ZMod n => (g:ZMod n)*d) F,
      sum_filter,mul_sum]
    apply sum_congr rfl
    intro d _
    rw [sum_const,nsmul_eq_mul,fiber_multiple gn]
    split <;> simp
  have restrict (s : Finset ℕ) (sn : ∀ i ∈ s, i ∣ n) (g : ℕ) (gn : g ∣ n) :
      ∑ d ∈ univ.filter (fun d : ZMod n => g ∣ d.val ∧ ∀ i ∈ s, ¬i ∣ d.val), F d = 0 := by
    induction s using Finset.induction_on generalizing g with
    | empty => simpa using base g gn
    | @insert a s ha ih =>
      have an := sn a (mem_insert_self _ _)
      have t : ∀ i ∈ s, i ∣ n := fun i hi => sn i (mem_insert_of_mem hi)
      have all := ih t g gn
      rw [← sum_filter_add_sum_filter_not _ (fun d : ZMod n => a ∣ d.val),
        filter_filter, filter_filter] at all
      have e : (fun d : ZMod n => (g ∣ d.val ∧ ∀ i ∈ s, ¬i ∣ d.val) ∧ a ∣ d.val) =
          (fun d => Nat.lcm g a ∣ d.val ∧ ∀ i ∈ s, ¬i ∣ d.val) := by
        funext d; apply propext; simp only [Nat.lcm_dvd_iff]; tauto
      simp only [e,ih t _ (Nat.lcm_dvd gn an),zero_add] at all
      convert all using 2
      ext d
      simp only [mem_filter,mem_univ, true_and,forall_mem_insert]
      tauto
  let s := (range (n+1)).filter (fun i => i ∣ n ∧ 1 < i)
  have sn : ∀ i ∈ s, i ∣ n := fun i hi => (mem_filter.mp hi).2.1
  convert restrict s sn 1 (one_dvd _) using 2
  ext d
  simp only [mem_filter,mem_univ,true_and,one_dvd]
  constructor
  · intro cop i hi t
    have a := (mem_filter.mp hi).2
    have h := Nat.dvd_gcd t a.1
    rw [cop.gcd_eq_one,Nat.dvd_one] at h
    exact a.2.ne h.symm
  intro good
  have pos := Nat.gcd_pos_of_pos_right d.val (NeZero.pos n)
  have h := Nat.gcd_dvd_right d.val n
  have small := Nat.le_of_dvd (NeZero.pos n) h
  show Nat.gcd d.val n = 1
  by_contra ne
  exact good _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h,by omega⟩) (Nat.gcd_dvd_left _ _)

assert_kernel_only sieve

end
end TetraStereo.Four

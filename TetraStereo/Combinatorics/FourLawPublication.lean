import TetraStereo.Combinatorics.FourLawPrimeEvidence
import TetraStereo.Combinatorics.FourLawSZResults
import TetraStereo.Combinatorics.FourLawPanels
import TetraStereo.Combinatorics.FourLawDistinct
import TetraStereo.Combinatorics.FourLawPrimitiveTen
import TetraStereo.Combinatorics.FourLawSixGrid

/-! Prime ring reconstruction. This file states the scanner results directly
in terms of nonzero steps, and gives a version requiring no repeated offsets. -/
namespace TetraStereo.Four.PrimeRing
open Finset Law Law.Spectral Law.Spectral.Split.Fourfold
open Law.Spectral.Anchor.Resolve.Seven.Decagon
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}

theorem reconstruction (v w : ZMod p → Bool) :
    movingCounts 12 v = movingCounts 12 w ↔
      ∃ (a : ZMod p) (d : (ZMod p)ˣ), v = step a d w ∨ v = flip (step a d w) :=
  (moving_twelve p v w).trans has_view

theorem five_marks (hp : 5 ∣ p-1) :
    ∃ v w : ZMod p → Bool, (ones v).card = 5 ∧ (ones w).card = 5 ∧
      movingCounts 4 v = movingCounts 4 w ∧ v ∉ views w ∧
      movingCounts 6 v ≠ movingCounts 6 w := by
  have prime := (Fact.out : p.Prime)
  have bound := prime.two_le
  have ne : p ≠ 6 := by
    intro e
    rw [e] at prime
    exact (by decide : ¬ Nat.Prime 6) prime
  obtain ⟨t,h⟩ := exists_t hp
  obtain ⟨tie,apart,sep⟩ := witnesses (by omega) h
  refine ⟨left t,right t,(sizes h).1,(sizes h).2,?_,apart,?_⟩
  · rw [no_zero_step (by decide),no_zero_step (by decide),one_arity (by decide) (by decide)]
    exact project_scans (by decide : 4 ≤ 5) tie
  rw [no_zero_step (by decide),no_zero_step (by decide)]
  exact sep

/-- A single reading, at the offsets 0 and 1. -/
def calibration (v : ZMod p → Bool) := movingCounts 2 v ⟨[1],rfl⟩

private theorem rescale (v : ZMod p → Bool) (i : ZMod p) (hi : i ≠ 0) :
    negative [0,i] v = negative [0,1] v := by
  unfold negative
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft₀ i hi)]
  simp only [Equiv.mulLeft₀_apply,cons_prod,nil_prod,step,zero_mul,one_mul]

theorem calibrate (h : calibration v = calibration w) : movingCounts 2 v = movingCounts 2 w := by
  unfold calibration at h
  rw [no_zero_step (by decide),no_zero_step (by decide)] at h ⊢
  funext xs
  obtain ⟨l,hl⟩ := xs
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
  change negative [0,i] v = negative [0,i] w
  by_cases hi : i = 0
  · subst i
    simp [negative,cons_prod,nil_prod,spin_sq]
  rw [rescale v i hi,rescale w i hi]
  exact h

/-- Use two consecutive even sizes, shortening them for the small primes. -/
def width (p : ℕ) := min 12 (max 2 (2*((p+1)/4)))

theorem width_spec (p : ℕ) [Fact p.Prime] :
    Even (width p) ∧ 2 ≤ width p ∧ width p ≤ 12 ∧ width p ≤ p := by
  have bound := (Fact.out : p.Prime).two_le
  unfold width
  refine ⟨?_,by omega,by omega,by omega⟩
  rcases le_total 12 (max 2 (2*((p+1)/4))) with a|a
  · rw [min_eq_left a]; decide
  rw [min_eq_right a]
  rcases le_total 2 (2*((p+1)/4)) with b|b
  · rw [max_eq_right b]; exact even_two_mul _
  rw [max_eq_left b]; decide

theorem distinct (h : calibration v = calibration w)
    (low : ∀ S : Finset (ZMod p), S.card = width p - 2 → Distinct.negatives v S = Distinct.negatives w S)
    (high : ∀ S : Finset (ZMod p), S.card = width p → Distinct.negatives v S = Distinct.negatives w S) :
    v ∈ views w := by
  have pair := calibrate h
  rcases (Fact.out : p.Prime).eq_two_or_odd with eq|odd
  · rw [no_zero_step (by decide),no_zero_step (by decide),one_arity (by decide) (by decide)] at pair
    exact minority_bound (by decide : Even 2) (by decide) (by omega) v w pair
  have hp := Nat.odd_iff.mpr odd
  obtain ⟨ev,two,_,_⟩ := width_spec p
  have em : Even (width p - 2) := by
    obtain ⟨k,e⟩ := ev
    exact ⟨k-1,by omega⟩
  have small : 2*(width p-2) < p := by unfold width; omega
  have eq := Distinct.scanner hp em small pair
    ((Distinct.level_iff _).mpr (by rw [Nat.sub_add_cancel two]; exact high))
    ((Distinct.level_iff _).mpr low)
  rw [Nat.sub_add_cancel two] at eq
  by_cases big : width p = 12
  · rw [big] at eq
    exact (cutoff.mp (twelve p)) v w eq
  exact minority_bound ev two (by unfold width at *; omega) v w eq

assert_kernel_only reconstruction

open Law.Spectral.Reduction

/-- The reference-only implication needed from the two written single-word
lemmas. Its hypothesis never mentions an equal-table rival. -/
def ResidueCover (v : ZMod p → Bool) : Prop :=
  12 ∣ p-1 → (¬ FourthTest v (mode p 2)) →
    ∃ i j : ℕ, Odd i ∧ Odd j ∧ 3 ∣ i ∧ ¬ 3 ∣ j ∧
      Live v (mode p i) ∧ Live v (mode p j)

theorem ten_of_cover (hp : Odd p) (two : pairFourier (ones v) 2 ≠ 0)
    (cover : ResidueCover v) (w : ZMod p → Bool) :
    movingCounts 10 v = movingCounts 10 w ↔ v ∈ views w := by
  rw [no_zero_step (by decide),no_zero_step (by decide)]
  by_cases h : FourthTest v (mode p 2)
  · exact primitive_ten hp two h w
  exact primitive_mixed_ten hp two (fun dvd => cover dvd h) w

assert_kernel_only ten_of_cover
assert_kernel_only PrimeEvidence.eleven_counts
assert_kernel_only PrimeEvidence.equilateral
assert_kernel_only PrimeEvidence.coset_constant
assert_kernel_only PrimeEvidence.quadratic
#print axioms ten_of_cover
#print axioms PrimeEvidence.eleven_counts
#print axioms PrimeEvidence.equilateral
#print axioms PrimeEvidence.coset_constant
#print axioms PrimeEvidence.quadratic
assert_kernel_only five_marks
assert_kernel_only calibrate
assert_kernel_only width_spec
assert_kernel_only distinct
assert_kernel_only prime_bounds
assert_kernel_only infinitely_many
assert_kernel_only TopDegree.parity_iff_top
assert_kernel_only Panels.iff_scans
assert_kernel_only primitive_eight
assert_kernel_only primitive_ten
assert_kernel_only primitive_mixed_ten
assert_kernel_only SixGrid.sixth_root
#print axioms reconstruction
#print axioms five_marks
#print axioms distinct
#print axioms prime_bounds
#print axioms infinitely_many
#print axioms TopDegree.parity_iff_top
#print axioms Panels.iff_scans
#print axioms primitive_eight
#print axioms primitive_ten
#print axioms primitive_mixed_ten
#print axioms SixGrid.sixth_root
end
end TetraStereo.Four.PrimeRing

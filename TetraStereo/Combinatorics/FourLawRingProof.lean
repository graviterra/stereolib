import TetraStereo.Combinatorics.FourLawCycExample
import TetraStereo.Combinatorics.FourLawRingSix
import TetraStereo.Combinatorics.FourLawRingMoments
import TetraStereo.Combinatorics.FourLawSeries

/-! Prime-ring reconstruction from a primitive pair coefficient at ten
offsets, or from two active Fourier orders on a symmetric ring at six. -/
namespace TetraStereo.Four.PrimeRing
open Law Law.Spectral Law.Spectral.Split.Fourfold Law.Spectral.Reduction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool}

/-- The mixed test is automatic in the absence of a fourth-order witness. -/
theorem residue_cover (hp : Odd p) (two : pairFourier (ones v) 2 ≠ 0) :
    ResidueCover v := by
  intro dvd q
  obtain ⟨i,oi,di,li⟩ := Rings.equilateral hp dvd two q
  suffices ∃ j, Odd j ∧ ¬ 3 ∣ j ∧ Live v (mode p j) by
    obtain ⟨j,oj,dj,lj⟩ := this
    exact ⟨i,j,oi,oj,di,dj,li,lj⟩
  by_contra! miss
  obtain ⟨w,vw,pos,small,cen⟩ := Rings.choose_word hp dvd two q
  obtain ⟨a,b⟩ := Rings.asymmetric hp dvd two q vw
  exact Series.rigid (ones w) pos small dvd cen a b (Rings.pair_gap hp dvd two q vw)
    (fun n _ _ => Rings.triple_gap q vw miss n)

/-- A nonzero primitive pair coefficient suffices at ten offsets.
There is no additional test on triple or fourth-order support. -/
theorem ten_primitive (hp : Odd p) (two : pairFourier (ones v) 2 ≠ 0)
    (w : ZMod p → Bool) :
    movingCounts 10 v = movingCounts 10 w ↔ v ∈ views w :=
  ten_of_cover hp two (residue_cover hp two) w

open Finset

/-- An arithmetic test for the primitive pair hypothesis. The two sums
can be taken in the original coordinates, before centering. -/
theorem ten_moments (hp : Odd p)
    (test : ((ones v).card : ZMod p) * (∑ a ∈ ones v, a^2) ≠ (∑ a ∈ ones v, a)^2)
    (w : ZMod p → Bool) :
    movingCounts 10 v = movingCounts 10 w ↔ v ∈ views w := by
  have formula (X : Finset (ZMod p)) :
      Midpoint.B X 2 = 2 * (X.card * (∑ a ∈ X, a^2) - (∑ a ∈ X, a)^2) := by
    have r (a : ZMod p) : (∑ b ∈ X, (a-b)^2) =
        X.card*a^2 - (2*a)*(∑ b ∈ X, b) + ∑ b ∈ X, b^2 := by
      simp only [show ∀ b : ZMod p, (a-b)^2 = a^2 - (2*a)*b + b^2 by intro b;ring,
        sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
      rw [mul_sum X (fun b => b) (2*a)]
    simp only [Midpoint.B,r,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const,nsmul_eq_mul]
    rw [← mul_sum X (fun a => a) 2]
    ring
  apply ten_primitive hp _ w
  apply moment_detect (by decide)
  rw [formula]
  exact mul_ne_zero (MirrorBits.nonzero_two hp) (sub_ne_zero.mpr test)

assert_kernel_only ten_moments
#print axioms ten_moments

assert_kernel_only Binary.Cyclic.At73.recovered
#print axioms Binary.Cyclic.At73.recovered
assert_kernel_only residue_cover
assert_kernel_only ten_primitive
assert_kernel_only six_symmetric
assert_kernel_only Binary.Cyclic.two_fourier_orders
assert_kernel_only Binary.Cyclic.coset_deck
assert_kernel_only Midpoint.Free.deck
assert_kernel_only Series.rigid
assert_kernel_only Rings.equilateral
assert_kernel_only reconstruction
#print axioms residue_cover
#print axioms ten_primitive
#print axioms six_symmetric
#print axioms Binary.Cyclic.two_fourier_orders
#print axioms Binary.Cyclic.coset_deck
#print axioms Midpoint.Free.deck
#print axioms Series.rigid
#print axioms Rings.equilateral
#print axioms reconstruction

end
end TetraStereo.Four.PrimeRing

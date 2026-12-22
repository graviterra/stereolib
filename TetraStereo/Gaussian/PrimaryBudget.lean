import TetraStereo.Gaussian.PrimaryAllocation
import TetraStereo.Gaussian.PrimaryAssembly
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Graviterra — comparison of an entire primary mixture with its generic term

A single bound on all weighted companion deviations gives the sum of the
largest h slopes as an upper bound for the absolute discrepancy of the
whole mixture. The signed series are justified by domination.
-/

noncomputable section
namespace Graviterra.Primary.Law
open Finset
variable {ι : Type*}

def deviation (D : Law ι) (g : ℝ) (f : ι → ℕ → ℝ) (p : ι) :=
  ∑' i, D.weights.atom p i * (f p i - g)

variable (D : Law ι) (degree : ι → ℕ) {a : ℕ} {g : ℝ} {f : ι → ℕ → ℝ} {x : ι → ℝ}

theorem deviation_bound (hx : ∀ p, 0 ≤ x p)
    (e : ∀ p i, |f p i - g| ≤ clipped a (degree p) i (x p)) (p : ι) :
    Summable (fun i => D.weights.atom p i * (f p i - g)) ∧
      ‖D.deviation g f p‖ ≤ D.gain degree a p (x p) := by
  have h := (D.primary p).response_series a (degree p) (hx p)
  have le (i) : ‖D.weights.atom p i * (f p i - g)‖ ≤
      (D.primary p).weight i * clipped a (degree p) i (x p) := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (D.weights.nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (e _ _) (D.weights.nonneg _ _)
  exact ⟨Summable.of_norm_bounded h.summable le,tsum_of_norm_bounded h le⟩

theorem signed_mean (hx : ∀ p, 0 ≤ x p)
    (e : ∀ p i, |f p i - g| ≤ clipped a (degree p) i (x p))
    (hg : Summable (fun p => D.gain degree a p (x p))) :
    D.mean g f - g = ∑' p, D.deviation g f p := by
  have h := D.deviation_bound degree hx e
  have ts : Summable (D.deviation g f) :=
    Summable.of_norm_bounded hg (fun p => (h p).2)
  have aeq (p : ι) : (∑' i, D.weights.atom p i * f p i) =
      D.deviation g f p + D.weights.mass p * g := by
    have v := (h p).1.hasSum.add (((D.weights.series p).mul_right g).hasSum)
    rw [tsum_mul_right] at v
    apply HasSum.tsum_eq
    apply v.congr_fun
    intro i
    ring
  rw [mean]
  simp_rw [aeq]
  rw [ts.tsum_add (D.weights.mass_series.mul_right g),tsum_mul_right, Weights.generic]
  ring

variable [DecidableEq ι] [Nonempty ι]

theorem budget (hd : ∀ p, 0 < degree p) (ha : 0 < a)
    (m : Multiset ι) (top : (D.prices degree a hd).Top m)
    (hx : ∀ p, 0 ≤ x p)
    (cost : ∀ s : Finset ι, ∑ p ∈ s, x p ≤ (m.card:ℝ))
    (e : ∀ p i, |f p i - g| ≤ clipped a (degree p) i (x p)) :
    |D.mean g f - g| ≤ Prices.payoff (D.gain degree a) m := by
  have hs := D.supports degree hd ha
  have upper := hs.optimal top x hx cost
  have hg := summable_of_sum_le (fun p => hs.nonneg p _ (hx p)) upper
  rw [D.signed_mean degree hx e hg, ← Real.norm_eq_abs]
  exact (tsum_of_norm_bounded hg.hasSum (fun p =>
    (D.deviation_bound degree hx e p).2)).trans (hs.optimal_sum top x hx cost)

end Graviterra.Primary.Law

namespace Graviterra.Primary.Law.System
variable {ι : Type*} {D : Law ι} {g g' : ℝ} {f f' : ι → ℕ → ℝ}
  (S : D.System g f) (T : D.System g' f')

include S
theorem inner_series (p : ι) : Summable (fun i => D.weights.atom p i * f p i) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (D.weights.nonneg _ _) (S.nonneg p i))
    (fun i => mul_le_mul_of_nonneg_left (S.bound p i) (D.weights.nonneg _ _))
    ((D.weights.series p).mul_right S.arity)

theorem outer_series : Summable (fun p => ∑' i, D.weights.atom p i * f p i) := by
  apply Summable.of_nonneg_of_le
    (fun p => tsum_nonneg (fun i => mul_nonneg (D.weights.nonneg _ _) (S.nonneg p i))) _
      (D.weights.mass_series.mul_right S.arity)
  intro p
  exact ((S.inner_series p).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (S.bound p i) (D.weights.nonneg _ _))
    ((D.weights.series p).mul_right S.arity)).trans_eq (tsum_mul_right ..)

include T
theorem difference : S.rank - T.rank = D.mean (g-g') (fun p i => f p i - f' p i) := by
  have e (p : ι) : (∑' i, D.weights.atom p i * (f p i - f' p i)) =
      (∑' i, D.weights.atom p i * f p i) - ∑' i, D.weights.atom p i * f' p i := by
    simp_rw [mul_sub]
    exact (S.inner_series p).tsum_sub (T.inner_series p)
  rw [S.rank_eq,T.rank_eq]
  unfold mean
  simp_rw [e]
  rw [S.outer_series.tsum_sub T.outer_series,mul_sub]
  ring

end Graviterra.Primary.Law.System

#print axioms Graviterra.Primary.Law.signed_mean
#print axioms Graviterra.Primary.Law.budget
#print axioms Graviterra.Primary.Law.System.difference

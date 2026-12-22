import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

/-!
# Graviterra — a discrete probability law on degrees

An index k denotes degree k+1. The separate point at infinity accounts
for all missing finite mass. The transform at n is the mean positive
part of length n+1 minus degree. Discrete second differences invert it.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Finset Filter Topology

@[ext] structure DegreeLaw where
  mass : ℕ → ℝ
  infinity : ℝ
  finite_nonneg : ∀ k, 0 ≤ mass k
  infinity_nonneg : 0 ≤ infinity
  total : HasSum mass (1-infinity)

namespace DegreeLaw

def transform (p : DegreeLaw) (n : ℕ) :=
  ∑ k ∈ range n, ((n:ℝ)-(k:ℝ)) * p.mass k

def cdf (p : DegreeLaw) (n : ℕ) := ∑ k ∈ range (n+1), p.mass k

@[simp] theorem initial (p : DegreeLaw) : p.transform 0 = 0 := by simp [transform]

theorem step (p : DegreeLaw) (n : ℕ) :
    p.transform (n+1) - p.transform n = p.cdf n := by
  unfold transform cdf
  rw [sum_range_succ,sum_range_succ p.mass,Nat.cast_succ]
  have a (k : ℕ) : ((n:ℝ)+1-(k:ℝ)) * p.mass k =
      ((n:ℝ)-(k:ℝ)) * p.mass k + p.mass k := by
    rw [add_sub_right_comm,add_mul,one_mul]
  simp only [a,sum_add_distrib,sub_self,zero_mul,zero_add]
  abel

theorem mass_zero (p : DegreeLaw) : p.mass 0 = p.transform 1 := by
  simpa [cdf] using (step p 0).symm

theorem mass_succ (p : DegreeLaw) (k : ℕ) :
    p.mass (k+1) = (p.transform (k+2) - p.transform (k+1)) -
      (p.transform (k+1) - p.transform k) := by
  rw [step,step,cdf,cdf,sum_range_succ]
  abel

theorem injective : Function.Injective transform := by
  intro p q e
  have h : p.mass = q.mass := by
    funext k
    cases k with
    | zero => rw [mass_zero,mass_zero,e]
    | succ k => rw [mass_succ,mass_succ,e]
  have eq := p.total
  rw [h] at eq
  exact DegreeLaw.ext h (sub_right_inj.mp (eq.unique q.total))

def differences (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | k+1 => a (k+1) - a k

theorem cumulate (a : ℕ → ℝ) (n : ℕ) : ∑ k ∈ range (n+1), differences a k = a n := by
  induction n with
  | zero => simp [differences]
  | succ n ih => rw [sum_range_succ,ih,differences]; abel

variable (a : ℕ → ℝ) (pos : ∀ n, 0 ≤ a n) (inc : Monotone a) (bound : ∀ n, a n ≤ 1)
include pos inc
theorem positive (n : ℕ) : 0 ≤ differences a n := by
  cases n with
  | zero => exact pos 0
  | succ k => exact sub_nonneg.mpr (inc (Nat.le_succ k))

include bound
theorem summation : HasSum (differences a) (⨆ n, a n) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (positive a pos inc) _).mpr
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [cumulate]
  exact tendsto_atTop_ciSup inc ⟨1, by rintro _ ⟨n,rfl⟩; exact bound n⟩

def ofSlopes : DegreeLaw where
  mass := differences a
  infinity := 1 - ⨆ n, a n
  finite_nonneg := positive a pos inc
  infinity_nonneg := sub_nonneg.mpr (ciSup_le bound)
  total := by rw [sub_sub_cancel]; exact summation a pos inc bound

theorem recover (f : ℕ → ℝ) (start : f 0 = 0) (df : ∀ n, f (n+1) - f n = a n) :
    (ofSlopes a pos inc bound).transform = f := by
  funext n
  induction n with
  | zero => rw [initial,start]
  | succ n ih =>
    have h := step (ofSlopes a pos inc bound) n
    rw [ih] at h
    exact sub_left_inj.mp (h.trans ((cumulate a n).trans (df n).symm))

#print axioms step
#print axioms injective
#print axioms summation
#print axioms recover

end DegreeLaw
end Graviterra.ScalarIteration
end

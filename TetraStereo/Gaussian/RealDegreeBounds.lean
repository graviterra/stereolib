import TetraStereo.Gaussian.RealDegreeRounding

/-!
# Graviterra — sharp envelopes from the integer degree law

In the cell [k+1,k+2], convexity gives the chord as an upper bound.
Extending the preceding and following unit secants gives two lower
bounds. The difference is controlled by precisely two adjacent atoms.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set ScalarIteration

def knot (k : ℕ) : ℝ := (k:ℝ)+1

theorem knot_succ (k : ℕ) : knot (k+1) = knot k + 1 := by
  rw [knot,knot,Nat.cast_succ]

theorem knot_mono : Monotone knot := fun _ _ h => add_le_add (Nat.cast_le.mpr h) le_rfl

theorem knot_one (k : ℕ) : 1 ≤ knot k := le_add_of_nonneg_left (Nat.cast_nonneg _)

structure Fits (p : DegreeLaw) (f : ℝ → ℝ) : Prop where
  profile : Profile f
  sample : ∀ k, f (knot k) = p.transform k

def chord (p : DegreeLaw) (k : ℕ) (t : ℝ) := p.transform k + t * p.cdf k

def width (p : DegreeLaw) (k : ℕ) (t : ℝ) :=
  min (t * p.mass k) ((1-t) * p.mass (k+1))

theorem chord_eq (p : DegreeLaw) (k : ℕ) (t : ℝ) :
    chord p k t = (1-t)*p.transform k + t*p.transform (k+1) := by
  rw [chord,← DegreeLaw.step]
  ring

variable {p : DegreeLaw} {f : ℝ → ℝ} {k : ℕ} {t : ℝ}

theorem width_nonneg (p : DegreeLaw) (k : ℕ) (h : t ∈ Icc (0:ℝ) 1) :
    0 ≤ width p k t :=
  le_min (mul_nonneg h.1 (p.finite_nonneg k))
    (mul_nonneg (sub_nonneg.mpr h.2) (p.finite_nonneg _))

theorem Profile.before (h : Profile f) (m x : ℝ) (le : m ≤ x) :
    (f m - f (m-1)) * (x-m) ≤ f x - f m := by
  rcases le.eq_or_lt with rfl|lt
  · rw [sub_self,mul_zero,sub_self]
  have e := h.convex.slope_mono_adjacent (mem_univ (m-1)) (mem_univ x)
    (sub_lt_self m zero_lt_one) lt
  rw [show m-(m-1) = 1 by ring,div_one] at e
  exact (le_div_iff₀ (sub_pos.mpr lt)).mp e

theorem Profile.after (h : Profile f) (m x : ℝ) (le : x ≤ m) :
    f m - f x ≤ (f (m+1)-f m) * (m-x) := by
  rcases le.eq_or_lt with rfl|lt
  · rw [sub_self,sub_self,mul_zero]
  have e := h.convex.slope_mono_adjacent (mem_univ x) (mem_univ (m+1)) lt (lt_add_one m)
  rw [add_sub_cancel_left,div_one] at e
  exact (div_le_iff₀ (sub_pos.mpr lt)).mp e

namespace Fits
variable (h : Fits p f)
include h

theorem prior (k : ℕ) :
    f (knot k) - f (knot k - 1) = p.cdf k - p.mass k := by
  rw [DegreeLaw.cdf,Finset.sum_range_succ,add_sub_cancel_right]
  cases k with
  | zero =>
    have e : knot 0 = 1 := by simp [knot]
    rw [e,h.profile.vanish _ le_rfl,sub_self,h.profile.vanish _ zero_le_one,sub_self,
      Finset.range_zero,Finset.sum_empty]
  | succ k =>
    have e : knot (k+1)-1 = knot k := by rw [knot_succ,add_sub_cancel_right]
    rw [e,h.sample,h.sample,DegreeLaw.step]
    rfl

theorem following (k : ℕ) :
    f (knot (k+1)+1) - f (knot (k+1)) = p.cdf k + p.mass (k+1) := by
  rw [← knot_succ,h.sample,h.sample,DegreeLaw.step,DegreeLaw.cdf,Finset.sum_range_succ]
  rfl

theorem upper (ht : t ∈ Icc (0:ℝ) 1) : f (knot k + t) ≤ chord p k t := by
  have e := h.profile.convex.2 (mem_univ (knot k)) (mem_univ (knot (k+1)))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,h.sample,h.sample,knot_succ] at e
  rw [chord_eq,show knot k + t = (1-t)*knot k + t*(knot k+1) by ring]
  exact e

theorem lower (ht : t ∈ Icc (0:ℝ) 1) :
    chord p k t - f (knot k + t) ≤ width p k t := by
  apply le_min
  · have a := h.profile.before (knot k) (knot k+t) (le_add_of_nonneg_right ht.1)
    rw [h.prior,h.sample,add_sub_cancel_left] at a
    unfold chord
    linarith only [a]
  have a := h.profile.after (knot (k+1)) (knot k+t) (by rw [knot_succ]; exact add_le_add le_rfl ht.2)
  rw [h.following,h.sample,knot_succ,add_sub_add_left_eq_sub] at a
  have b := DegreeLaw.step p k
  unfold chord
  linarith only [a,b]

theorem band (k : ℕ) (ht : t ∈ Icc (0:ℝ) 1) :
    chord p k t - f (knot k + t) ∈ Icc 0 (min (t*p.mass k) ((1-t)*p.mass (k+1))) :=
  ⟨sub_nonneg.mpr (h.upper ht),h.lower ht⟩

#print axioms prior
#print axioms following
#print axioms upper
#print axioms lower
#print axioms band

end Fits
end Graviterra.RealDegree
end

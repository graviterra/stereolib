import TetraStereo.Combinatorics.FourLawYFortyOne

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000


namespace Decagon
variable {p : ℕ} [Fact p.Prime] {t : ZMod p}
set_option maxHeartbeats 4000000

def Eq10 (t : ZMod p) : Prop := t^4 - t^3 + t^2 - t + 1 = 0

theorem exists_t (hp : 5 ∣ p-1) : ∃ t : ZMod p, Eq10 t := by
  obtain ⟨a,h⟩ := Boost.Direction.generator p
  have ho := h.eq_orderOf.symm
  let u := a^(orderOf a / 5)
  have hu : orderOf u = 5 := orderOf_pow_orderOf_div (by
    rw [ho]; exact (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne') (by rwa [ho])
  have one : u ≠ 1 := by intro e; rw [e,orderOf_one] at hu; contradiction
  have fifth : u^5 = 1 := by rw [← hu]; exact pow_orderOf_eq_one _
  refine ⟨-u,?_⟩
  unfold Eq10
  apply mul_left_cancel₀ (sub_ne_zero.mpr one)
  linear_combination fifth

def b (t : ZMod p) := t^3-t^2+t
def c (t : ZMod p) := t^3+t
def d (t : ZMod p) := t^2-t+1

def dark : Word p := fun _ => false
def shape (t z : ZMod p) := put 0 (put 1 (put t (put (b t) (put z dark))))
def left (t : ZMod p) := shape t (c t)
def right (t : ZMod p) := shape t (d t)

/-- Bézout identities valid in every characteristic. -/
structure Distinct (t : ZMod p) : Prop where
  a02 : 0 ≠ t
  a03 : 0 ≠ b t
  a04 : 0 ≠ c t
  a05 : 0 ≠ d t
  a12 : 1 ≠ t
  a13 : 1 ≠ b t
  a14 : 1 ≠ c t
  a15 : 1 ≠ d t
  a23 : t ≠ b t
  a24 : t ≠ c t
  a25 : t ≠ d t
  a34 : b t ≠ c t
  a35 : b t ≠ d t

theorem separate (h : Eq10 t) : Distinct t := by
  unfold Eq10 at h
  constructor <;> intro e <;> apply one_ne_zero (α := ZMod p)
  · linear_combination (t^3 - t^2 + t - 1) * e + (1) * h
  · simp only [b] at e; linear_combination (t^3 + t - 1) * e + (t^2+1) * h
  · simp only [c] at e; linear_combination (t-1) * e + (1) * h
  · simp only [d] at e; linear_combination (t^3-1) * e + (t) * h
  · linear_combination (t^3+t) * e + (1) * h
  · simp only [b] at e; linear_combination (t) * e + (1) * h
  · simp only [c] at e; linear_combination (t^3-t^2+t) * e + (t^2+1) * h
  · simp only [d] at e; linear_combination (t^2+1) * e + (1) * h
  · simp only [b] at e; linear_combination (-t^3+t^2+1) * e + (-t^2+t+1) * h
  · simp only [c] at e; linear_combination (t^2) * e + (t+1) * h
  · simp only [d] at e; linear_combination (-2*t^3+t^2-t+2) * e + (3-2*t) * h
  · simp only [b,c] at e; linear_combination (t^3) * e + (t+1) * h
  · simp only [b,d] at e; linear_combination (-t^2-t-1) * e + (t) * h

assert_kernel_only exists_t
assert_kernel_only separate

end Decagon

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven

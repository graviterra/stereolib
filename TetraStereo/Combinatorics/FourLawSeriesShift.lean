import TetraStereo.Combinatorics.FourLawSeriesFirst

namespace TetraStereo.Four.Series
noncomputable section
open Finset PowerSeries
open scoped Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K]

variable {p : ℕ} [Fact p.Prime] {f : PowerSeries (ZMod p)}

theorem sixth (big : 6 < p) (h : Clean p f) (cen : coeff 1 f = 0)
    (six : coeff 6 (triple f) = 0) :
    8*(coeff 2 f)^3+9*(coeff 3 f)^2 = 0 := by
  have p4 := h.pair 4 (by omega) (by unfold Ban; decide)
  have p6 := h.pair 6 big (by unfold Ban; decide)
  have t := triple_coeff f (show 2 ≤ 6 by decide)
  rw [six,Polynomial.coeff_zero] at t
  norm_num [core,sum_range_succ,h.unit,cen,Nat.choose] at p4 p6 t
  linear_combination -2*t - 15*p6 + 6 * coeff 2 f * p4

theorem translate_low {s : Finset (ZMod p)} (hs : (s.card : ZMod p) ≠ 0) (big : 6 < p)
    (cen : ∑ i ∈ s, i = 0) (e : ZMod p)
    (a : e^2 = -2*coeff 2 (jet s)) (b : e^3 = 3*coeff 3 (jet s)) :
    coeff 1 (jet (Midpoint.move s e)) = e ∧
    coeff 2 (jet (Midpoint.move s e)) = 0 ∧
    coeff 3 (jet (Midpoint.move s e)) = 0 := by
  have inj : Function.Injective (· + e) := fun _ _ z => add_right_cancel z
  have t : Midpoint.S (Midpoint.move s e) 1 = s.card * e := by
    simp only [Midpoint.S,Midpoint.move,sum_image inj.injOn]
    simp [sum_add_distrib,cen]
  have t2 : Midpoint.S (Midpoint.move s e) 2 = Midpoint.S s 2 + s.card * e^2 := by
    have form (x : ZMod p) : (x+e)^2 = x^2+2*e*x+e^2 := by ring
    simp only [Midpoint.S,Midpoint.move,sum_image inj.injOn]
    simp [form,sum_add_distrib]
    rw [← mul_sum s (fun x => x),cen,mul_zero]
  have t3 : Midpoint.S (Midpoint.move s e) 3 =
      Midpoint.S s 3 + 3*e*Midpoint.S s 2 + s.card * e^3 := by
    have form (x : ZMod p) : (x+e)^3 = x^3+3*e*x^2+3*e^2*x+e^3 := by ring
    simp only [Midpoint.S,Midpoint.move,sum_image inj.injOn]
    simp [form,sum_add_distrib,← mul_sum]
    rw [← mul_sum s (fun x => x),cen,mul_zero]
  have m2 := jet_coeff hs (by omega : 2 < p)
  have m3 := jet_coeff hs (by omega : 3 < p)
  norm_num [Nat.factorial] at m2 m3
  have z2 : Midpoint.S (Midpoint.move s e) 2 = 0 := by
    linear_combination t2 - m2 + s.card * a
  have z3 : Midpoint.S (Midpoint.move s e) 3 = 0 := by
    linear_combination t3 - m3 - 3*e*m2 + 3*e*s.card*a - 2*s.card*b
  simp [jet,t,z2,z3,Midpoint.move_size,hs,mul_div_cancel_left₀]

theorem low_clean (big : 6 < p) (h : Clean p f)
    (f2 : coeff 2 f = 0) (f3 : coeff 3 f = 0) : coeff 4 f = 0 ∧ coeff 5 f = 0 := by
  have p4 := h.pair 4 (by omega) (by unfold Ban; decide)
  norm_num [core,sum_range_succ,h.unit,f2,f3] at p4
  have f4 : coeff 4 f = 0 := by
    have n2 : (2:ZMod p) ≠ 0 := by simpa using nz 2 (by decide) (by omega : 2<p)
    apply mul_left_cancel₀ n2
    linear_combination p4
  have p5 := h.one (by omega : 5<p) (by unfold OddBan; decide)
  norm_num [core,sum_range_succ,h.unit,f2,f3,f4] at p5
  have n5 : (5:ZMod p) ≠ 0 := by simpa using nz 5 (by decide) (by omega : 5<p)
  refine ⟨f4,?_⟩
  exact p5.resolve_right n5

structure Shape (p : ℕ) (f : PowerSeries K) : Prop extends Clean p f where
  lead : coeff 1 f ≠ 0
  flat : ∀ i, 2 ≤ i → i ≤ 5 → coeff i f = 0
  clear : ∀ i, 0 < i → i%12=0 → coeff i f = 0

end
end TetraStereo.Four.Series

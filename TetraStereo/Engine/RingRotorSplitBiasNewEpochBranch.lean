import TetraStereo.Engine.RingRotorSplitBiasNewEpochFlag

/-! # Recovering conditional step probabilities from the two stopped likelihoods -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open BrownianPath
variable {a t : ℝ} {ω : BrownianPath}

def chance (u : ℝ) (b : Bool) := if b then (1+u)/2 else (1-u)/2

theorem two_children {u X Y z : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hz : z = (1+u)/(1-u)) (hh : z⁻¹*X + z*Y = X+Y) :
    X = chance u true * (X+Y) ∧ Y = chance u false * (X+Y) := by
  have hd := sub_pos.mpr hu.2
  have hp : 1 < z := by
    rw [hz,lt_div_iff₀ hd]
    linarith [hu.1]
  have hn : z ≠ 0 := (zero_lt_one.trans hp).ne'
  have hh' := congrArg (fun x => z*x) hh
  simp only [mul_add,← mul_assoc,mul_inv_cancel₀ hn,one_mul] at hh'
  have he : (z-1)*(z*Y-X) = 0 := by linarith
  have hy := (mul_eq_zero.mp he).resolve_left (sub_pos.mpr hp).ne'
  rw [hz,div_mul_eq_mul_div,sub_eq_zero,div_eq_iff hd.ne'] at hy
  simp only [chance,if_true,Bool.false_eq_true,if_false]
  constructor <;> linarith

namespace Epoch
variable (T : Epoch) (P : Process μ ℱ B)
variable [IsProbabilityMeasure μ] {E : Set BrownianPath}

theorem binary_mass (ha : 0 < a) {s u d : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hd : exp (2*d*a) = (1+u)/(1-u))
    (hE : MeasurableSet E) (hk : Known observed T.tick T.done E)
    (hs : ∀ᵐ ω ∂P.law 0, ω ∈ E → T.value ω = s) (b : Bool) :
    (P.law d).real (E ∩ {ω | T.bit ha ω = b}) = chance u b * (P.law d).real E := by
  let S := fun b => E ∩ {ω | T.bit ha ω = b}
  have hm (b : Bool) : MeasurableSet (S b) :=
    hE.inter ((T.bit_meas ha) (measurableSet_singleton b))
  have hsum (e : ℝ) :
      (P.law e).real (S true) + (P.law e).real (S false) = (P.law e).real E := by
    rw [← measureReal_union (by
      apply Set.disjoint_left.mpr
      exact fun ω h₁ h₂ => (by decide : true ≠ false) ((show T.bit ha ω = true from h₁.2).symm.trans h₂.2))
      (hm false)]
    congr 1
    ext ω
    cases h : T.bit ha ω <;> simp [S,h]
  have hh (b : Bool) :
      (P.law (-d)).real (S b) =
        exp (-(2*d*(s+(if b then a else -a)))) * (P.law d).real (S b) := by
    apply (T.step ha).reflect P (hm b)
      ((hk.later (T.step ha).stop (T.before ha)).inter (T.bit_known ha b))
    filter_upwards [hs,(T.step ha).done_ae P 0] with ω hw hd' he
    rw [T.bit_value ha hd',hw he.1,show T.bit ha ω = b from he.2]
  have hh' := hsum (-d)
  rw [hh,hh,T.reflect P hE hk hs,← hsum d] at hh'
  simp only [if_true,Bool.false_eq_true,if_false] at hh'
  have hxy := two_children (X := (P.law d).real (S true)) (Y := (P.law d).real (S false))
    hu hd (by
      apply mul_left_cancel₀ (exp_pos (-(2*d*s))).ne'
      rw [mul_add,← mul_assoc,← mul_assoc,← exp_neg,← exp_add,← exp_add]
      convert hh' using 1
      ring_nf)
  rw [← hsum d]
  cases b
  · exact hxy.2
  · exact hxy.1

assert_kernel_only binary_mass
end Epoch
end Panel
end TetraStereo.Engine.RingSaddle.Wiener

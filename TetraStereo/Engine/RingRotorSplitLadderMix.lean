import TetraStereo.Engine.RingRotorSplitLadderCross

/-! # Every finite linear combination of shared-bath scores is Gaussian -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair record record_regular)
open Launch (Bath bath join normal β k z w first second sensitivity gaussian_combine pair_law
  join_meas rest rest_meas)
open Spectral

variable {ι : Type*} [Fintype ι] (s c : ι → ℝ)
def mix (xs : List Pair) (ω : Bath) := ∑ i, c i * linear (noise (s i)) xs ω
def spread (xs : List Pair) := ∑ i, ∑ j, c i * c j * shared (s i) (s j) xs

@[fun_prop] theorem mix_meas (xs : List Pair) : Measurable (mix s c xs) := by
  unfold mix
  exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul (linear_meas ..)

theorem mix_law (xs : List Pair) :
    0 ≤ spread s c xs ∧
    (bath xs.length).map (mix s c xs) = gaussianReal 0 (spread s c xs).toNNReal := by
  induction xs generalizing c with
  | nil =>
    rw [List.length_nil,bath,Measure.map_dirac (mix_meas ..)]
    simp [linear,mix,spread,shared]
  | cons p xs ih =>
    let f := fun i => noise (s i)
    let m := fun i => record xs (f i)
    let u := ∑ i, c i*z p.v (f i) p.u (m i)
    let v := ∑ i, c i*w p.v (f i) p.u (m i)
    let d := fun i => c i*β p.v (f i) p.u (m i)
    obtain ⟨hn,he⟩ := ih d
    have hv : spread s c (p::xs) = (u^2+v^2)+spread s d xs := by
      simp only [spread,u,v,d,sq,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [shared]
      dsimp only [f,m]
      ring
    rw [hv]
    refine ⟨add_nonneg (by positivity) hn,?_⟩
    have hp := gaussian_combine (μ := normal.prod normal) (ν := bath xs.length)
      (s := fun q => u*q.1+v*q.2) (t := mix s d xs)
      (i := u^2+v^2) (j := spread s d xs) (by fun_prop) (mix_meas ..)
      (by positivity) hn (pair_law u v) he 1 1
    simp only [one_pow,one_mul] at hp
    rw [List.length_cons,bath,Measure.map_map (mix_meas ..) join_meas,← hp]
    congr 1
    funext y
    simp only [Function.comp_apply,mix,linear,join,show rest (Launch.push y.1 y.2) = y.2 from rfl,
      show Launch.push y.1 y.2 0 = y.1 from rfl,u,v,d,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [m,f]; ring

assert_kernel_only mix_law
end TetraStereo.Engine.RingSaddle.Vary

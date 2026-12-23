import TetraStereo.Engine.RingRotorSplitMatrixAnchorTight
import TetraStereo.Engine.RingRotorSplitLaunchNewGaussian

/-! # Gaussian laws on finite panels, including repeated labels -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor

open Launch (normal)
open Launch.FiniteShift (standard)
variable {ι : Type} [Fintype ι]

def linear (c : ι → ℝ) (x : ι → ℝ) := ∑ j, c j * x j

def Gaussian (P : ProbabilityMeasure (ι → ℝ)) (K : ι → ι → ℝ) :=
  ∀ c, (P : Measure (ι → ℝ)).map (linear c) =
    gaussianReal 0 (∑ j, ∑ k, c j*c k*K j k).toNNReal

variable {κ : Type} [Fintype κ]

def labels (l : ι → κ) : ProbabilityMeasure (ι → ℝ) :=
  ⟨(standard κ).map (fun x j => x (l j)),
    Measure.isProbabilityMeasure_map (measurable_pi_lambda _ fun j =>
      measurable_pi_apply (l j)).aemeasurable⟩

def delta [DecidableEq κ] (l : ι → κ) (j k : ι) : ℝ := if l j = l k then 1 else 0

theorem labels_gaussian [DecidableEq κ] (l : ι → κ) : Gaussian (labels l) (delta l) := by
  intro c
  let a : κ → ℝ := fun i => ∑ j, if l j = i then c j else 0
  have he : (fun x : κ → ℝ => linear c (fun j => x (l j))) = Launch.FiniteShift.score a := by
    funext x
    unfold linear Launch.FiniteShift.score
    simp only [a, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    simp
  have hv : Launch.FiniteShift.energy a = ∑ j, ∑ k, c j*c k*delta l j k := by
    have e (i : κ) : a i ^ 2 = ∑ j, if l j = i then c j * a i else 0 := by
      rw [sq]
      conv_lhs => lhs; unfold a
      simp [Finset.sum_mul]
    unfold Launch.FiniteShift.energy
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [a,Finset.mul_sum,delta,eq_comm]
  change ((standard κ).map (fun x j => x (l j))).map (linear c) = _
  rw [Measure.map_map (by unfold linear; fun_prop) (by fun_prop),
    Function.comp_def,he, Launch.FiniteShift.score_law, hv]

theorem marginal {P : ProbabilityMeasure (ι → ℝ)} {K : ι → ι → ℝ}
    (hp : Gaussian P K) (hd : ∀ i, K i i = 1) (i : ι) :
    (P : Measure (ι → ℝ)).map (Function.eval i) = normal := by
  classical
  have he : Function.eval i = linear (Pi.single i 1) := by
    ext x
    simp [linear,Pi.single_apply]
  rw [he,hp]
  simp [Pi.single_apply,hd,normal]

assert_kernel_only labels_gaussian
assert_kernel_only marginal
end TetraStereo.Engine.RingSaddle.Vary.Anchor

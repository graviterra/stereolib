import TetraStereo.Engine.RingRotorSplitMatrixRotDominate
import TetraStereo.Engine.RingRotorSplitStorageUnite

/-! # The measure class under replacement of one physical position -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)

open GaussianBound
open Split.Storage (Class white_volume)
open Split.Storage.Device (putRow put_meas)


abbrev Lab := Fin 2 → ℝ
abbrev Noise := Bath (Fin 2)

def forceOne (S : Model (Fin 2)) (x : Phase (Fin 2)) (n : ℕ) (w : Noise) (v : Lab) :=
  poke S n (WithLp.toLp 2 v - S.positions x w n) + w

lemma forceOne_meas (S : Model (Fin 2)) (x : Phase (Fin 2)) (n : ℕ) :
    Measurable (Function.uncurry (forceOne S x n)) := by
  have h := (S.measurable_positions x).comp (show Measurable (fun t : Noise × Lab => t.1) from measurable_fst)
  have hx := (measurable_pi_apply n).comp h
  refine measurable_pi_lambda _ fun j => ?_
  simp only [Function.uncurry,forceOne,poke,Pi.add_apply]
  split
  · have hm := (S.noise n).symm.continuous.measurable.comp
      ((S.B n).symm.continuous.measurable.comp
      (((WithLp.measurable_toLp _ _).comp measurable_snd).sub hx))
    exact ((EuclideanSpace.proj j.1).continuous.measurable.comp hm).add
      ((measurable_pi_apply j).comp measurable_fst)
  · fun_prop

lemma white_translate (d : Lab) :
    Class ((white (Fin 2)).map (fun z => d+z)) (white (Fin 2)) := by
  have h := white_volume.push (show Measurable (fun z => d+z) by fun_prop)
  have he : (volume : Measure Lab).map (fun z => d+z) = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self _
  rw [he] at h
  exact h.via white_volume.swap

variable {κ : ℝ} {s : ℕ → ℝ} [IsProbabilityMeasure μ] (hμ : Admits μ κ s)

omit [IsProbabilityMeasure μ] in
include hμ in
lemma poke_ac (S : Model (Fin 2)) (n : ℕ) (v : Plane) :
    μ.map (fun w => poke S n v + w) ≪ μ := by
  apply hμ
  intro j
  rw [← summable_nat_add_iff (n+1)]
  have hn (m : ℕ) : m + (n+1) ≠ n := by omega
  simp [poke,hn,Power.cost]

omit [IsProbabilityMeasure μ] in
include hμ in
lemma poke_class (S : Model (Fin 2)) (n : ℕ) (v : Plane) :
    Class (μ.map (fun w => poke S n v + w)) μ := by
  refine ⟨poke_ac hμ S n v,?_⟩
  have ht := (poke_ac hμ S n (-v)).map (measurable_const_add (poke S n v))
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at ht
  have he : poke S n (-v) = -poke S n v := by funext j; by_cases hj : j.2 = n <;> simp [poke,hj]
  rw [he,show (fun w => poke S n v+w) ∘ (fun w => -poke S n v+w) = id
    from funext fun w => add_neg_cancel_left _ w,Measure.map_id] at ht
  exact ht

assert_kernel_only forceOne_meas
assert_kernel_only white_translate
assert_kernel_only poke_class
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

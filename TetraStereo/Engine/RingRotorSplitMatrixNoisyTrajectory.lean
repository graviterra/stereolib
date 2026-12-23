import TetraStereo.Engine.RingRotorSplitMatrixNoisyTriangular

/-! # Removal of arbitrary coupled Borel kicks, path by path -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Coupled
variable {ι : Type} (M : Coupled ι)

def readings (a : ℝ) (xs : Schedule) (d : ι → ℝ) (ω : ι → Bath) (i : ι) :=
  read a xs (d i) (ω i)

@[fun_prop] theorem readings_meas (a : ℝ) (xs : Schedule) (d : ι → ℝ) :
    Measurable (readings a xs d) :=
  measurable_pi_lambda _ fun i => (read_meas ..).comp (measurable_pi_apply i)

theorem physical (xs : Schedule) (n : ℕ) (q v d c : ι → ℝ) (ω : ι → Bath)
    (hv : ∀ i, v i + M.f n q i = M.σ * d i + c i) :
    M.trajectory xs n q v ω = M.restore xs n q c (readings M.a xs d ω) := by
  induction xs generalizing n q v d c ω with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    let t := fun i => M.a * (v i + M.f n q i) + M.σ * (ω i 0).1
    let p := fun i => q i + r * M.b n * (v i + M.f n q i) + M.b n * t i +
      M.b n * M.σ * Real.sqrt e * (ω i 0).2
    let b := fun i => M.a * d i + (ω i 0).1
    let y := readings M.a ((r,e)::xs) d ω
    have hd : M.next n r q c (head y) = p := by
      funext i
      change q i + M.b n * (M.σ * ((r+M.a) * d i + (ω i 0).1 +
        Real.sqrt e * (ω i 0).2) + (r + M.a) * c i) = p i
      unfold p t
      rw [hv i]
      ring
    change prepend p (M.trajectory xs (n+1) p (t + M.g n p) (tail ω)) =
      prepend (M.next n r q c (head y)) (M.restore xs (n+1)
        (M.next n r q c (head y)) (M.advance n c (M.next n r q c (head y))) (tail y))
    rw [hd]
    apply congrArg (prepend p)
    apply ih (d := b)
    intro i
    simp only [Pi.add_apply,advance,t,b,hv]
    ring

theorem trajectory_meas (xs : Schedule) (n : ℕ) (q d : ι → ℝ) :
    Measurable (M.trajectory xs n q (fun i => M.σ * d i)) := by
  have he : M.trajectory xs n q (fun i => M.σ * d i) =
      (M.transform xs n q (M.f n q)) ∘ readings M.a xs d :=
    funext fun ω => M.physical xs n q _ d _ ω fun _ => rfl
  rw [he]
  exact (M.transform ..).measurable.comp (readings_meas ..)

variable [Fintype ι]

def positions (xs : Schedule) (q d : ι → ℝ) :=
  (Measure.pi fun _ : ι => bath xs.length).map (M.trajectory xs 0 q (fun i => M.σ * d i))

instance positions_prob (xs : Schedule) (q d : ι → ℝ) :
    IsProbabilityMeasure (M.positions xs q d) :=
  Measure.isProbabilityMeasure_map (M.trajectory_meas xs 0 q d).aemeasurable

theorem position_law (xs : Schedule) (q d : ι → ℝ) :
    M.positions xs q d = (Measure.pi fun i => law M.a xs (d i)).map
      (M.transform xs 0 q (M.f 0 q)) := by
  have hr : (Measure.pi fun _ : ι => bath xs.length).map (readings M.a xs d) =
      Measure.pi fun i => law M.a xs (d i) :=
    Measure.pi_map_pi (μ := fun _ : ι => bath xs.length)
      (f := fun i => read M.a xs (d i)) (fun _ => by fun_prop)
  rw [positions, ← hr, Measure.map_map (M.transform ..).measurable (readings_meas ..)]
  exact congrArg (fun f => (Measure.pi fun _ : ι => bath xs.length).map f)
    (funext fun ω => M.physical xs 0 q _ d _ ω fun _ => rfl)

theorem adjusted_law (xs : Schedule) (q d : ι → ℝ) :
    (M.positions xs q d).map (M.adjust xs 0 q (M.f 0 q)) =
      Measure.pi fun i => law M.a xs (d i) := by
  have hm : Measurable (M.adjust xs 0 q (M.f 0 q)) :=
    (M.transform xs 0 q (M.f 0 q)).symm.measurable
  rw [M.position_law, Measure.map_map hm (M.transform ..).measurable]
  have he : M.adjust xs 0 q (M.f 0 q) ∘ (M.transform xs 0 q (M.f 0 q)) = id :=
    funext (M.adjust_restore xs 0 q (M.f 0 q))
  rw [he, Measure.map_id]

assert_kernel_only physical
assert_kernel_only trajectory_meas
assert_kernel_only position_law
assert_kernel_only adjusted_law
end Coupled

end TetraStereo.Engine.RingSaddle.Launch.Parallel

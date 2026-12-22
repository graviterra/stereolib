import TetraStereo.Engine.RingRotorSplitDynamics
import TetraStereo.Engine.RingRotorSplitVary

/-! # Law-level inverse data for variable thermostats -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Dynamics
open Launch MeasureTheory ProbabilityTheory Filter Topology Inverse Set

variable (M : Dynamics) (x : ℝ)

theorem physical (n i : ℕ) (q v d c : ℝ) (ω : Bath)
    (hv : v + M.f i q = M.sigma i*d+c) :
    M.trajectory x n i q v ω =
      M.restore n i q c (Vary.read x (Inverse.segment M.pairs i n) d ω) := by
  induction n generalizing i q v d c ω with
  | zero => rfl
  | succ n ih =>
    have hrest (b : ℝ) (s : Record) : rest (push b s) = s := rfl
    simp only [trajectory, restore, Inverse.segment, Vary.read, hrest, push, hv, Physical.pairs]
    have hs := M.hs (i+1)
    have he : q + M.r i*M.b i*(M.sigma i*d+c) +
        M.b i*(M.damping i*(M.sigma i*d+c)+M.sigma (i+1)*(ω 0).1) +
        M.b i*M.sigma (i+1)*Real.sqrt x*(ω 0).2 =
        q + M.b i * (M.sigma (i+1)*((M.sigma i/M.sigma (i+1)*M.r i +
          M.sigma i/M.sigma (i+1)*M.damping i)*d+(ω 0).1+Real.sqrt x*(ω 0).2) +
          (M.r i+M.damping i)*c) := by field_simp; ring
    rw [he]
    congr 1
    apply ih
    unfold kick
    field_simp
    ring

def sufficient (q : ℝ) (n : ℕ) : Record → ℝ :=
  Vary.score x (Inverse.segment M.pairs 0 n) ∘ M.adjust n 0 q (M.f 0 q)

variable {x}


theorem finite_experiment (hx : 0 < x) (q : ℝ) (n : ℕ) :
    GaussianExperiment (M.finite x q n) (M.sufficient x q n) (window M.pairs 0 n x) := by
  have hl : ∀ i, (Inverse.segment M.pairs i n).length = n := by
    induction n with
    | zero => intro i; rfl
    | succ k ih => intro i; simp [Inverse.segment, ih]
  have H := Vary.experiment hx (Inverse.segment M.pairs 0 n)
  rw [segment_record, hl] at H
  have hm : Measurable (M.restore n 0 q (M.f 0 q)) :=
    M.restore_meas n 0 measurable_const measurable_const measurable_id
  have he : M.finite x q n = fun d =>
      ((bath n).map (Vary.read x (Inverse.segment M.pairs 0 n) d)).map
        (M.restore n 0 q (M.f 0 q)) := by
    funext d
    rw [finite, Measure.map_map hm (Vary.read_meas ..)]
    exact congrArg (fun f => (bath n).map f) (funext fun ω =>
      M.physical x n 0 q d d _ ω (by rw [M.initial,one_mul]))
  rw [he]
  apply H.transfer hm
  · exact (Vary.score_meas ..).comp (M.adjust_meas n 0 measurable_const measurable_const measurable_id)
  · intro y
    rw [sufficient, Function.comp_apply, M.inverse]

theorem full_experiment (hx : 0 < x) (q : ℝ) :
    GaussianExperiment (M.full x q) (terminal (M.full x q) (infoAt M.pairs 0 x))
      (infoAt M.pairs 0 x) := by
  have h : prefixes (M.full x q) (M.sufficient x q) (fun n => window M.pairs 0 n x) := by
    intro n
    simp only [M.marginal]
    exact M.finite_experiment hx q n
  exact h.experiment (Inverse.converges M.pairs 0 hx)
    (fun d => M.full_ac x q hx d 0) (M.full_ac x q hx 0 1)


instance finite_prob (x q : ℝ) (n : ℕ) (d : ℝ) : IsProbabilityMeasure (M.finite x q n d) :=
  Measure.isProbabilityMeasure_map (M.trajectory_meas ..).aemeasurable

end TetraStereo.Engine.RingSaddle.Dynamics

namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Set Inverse

/-- Twice the relative entropy from the zero launch to the unit launch,
computed solely from the two laws. Used only for the Gaussian experiments below. -/
def reading (P : ℝ → Measure Record) :=
  -2 * ∫ y, Real.log (((P 1).rnDeriv (P 0) y).toReal) ∂P 0

theorem GaussianExperiment.reading_eq {P : ℝ → Measure Record} [IsProbabilityMeasure (P 0)]
    {S : Record → ℝ} {j : ℝ} (h : GaussianExperiment P S j) : reading P = j := by
  have he : (P 1).rnDeriv (P 0) =ᵐ[P 0] fun y => tilt 1 j (S y) := by
    rw [h.density 1]
    exact Measure.rnDeriv_withDensity _ ((tilt_meas ..).comp h.meas)
  have hl : (fun y => Real.log (((P 1).rnDeriv (P 0) y).toReal)) =ᵐ[P 0]
      fun y => S y - j/2 := by
    filter_upwards [he] with y hy
    simp [hy,tilt, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hi : Integrable (fun t => t) (gaussianReal 0 j.toNNReal) :=
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  rw [reading, integral_congr_ae hl,
      ← integral_map (f := fun t : ℝ => t-j/2) h.meas.aemeasurable (by fun_prop), h.statistic,
      mul_zero, integral_sub hi (integrable_const _), integral_id_gaussianReal, integral_const,
      probReal_univ, one_smul]
  ring

end TetraStereo.Engine.RingSaddle.Launch

namespace TetraStereo.Engine.RingSaddle.Dynamics
open Launch Inverse Set
variable (M : Dynamics) {D : Set ℝ}

theorem finite_reading {x : ℝ} (hx : 0 < x) (q : ℝ) (n : ℕ) :
    reading (M.finite x q n) = record (Inverse.segment M.pairs 0 n) x := by
  rw [segment_record]
  exact (M.finite_experiment hx q n).reading_eq

theorem full_reading {x : ℝ} (hx : 0 < x) (q : ℝ) :
    reading (M.full x q) = infoAt M.pairs 0 x :=
  (M.full_experiment hx q).reading_eq


theorem finite_identification (hd : Samples D) (N : Dynamics) (q p : ℝ) (n m : ℕ) :
    EqOn (fun x => reading (M.finite x q n)) (fun x => reading (N.finite x p m)) D ↔
      code (Inverse.segment M.pairs 0 n) = code (Inverse.segment N.pairs 0 m) := by
  rw [← finite_samples hd]
  unfold EqOn
  exact forall_congr' fun _ => forall_congr' fun hx => by
    dsimp only
    rw [M.finite_reading (hd.1 hx), N.finite_reading (hd.1 hx)]

theorem infinite_identification (hd : Samples D) (N : Dynamics) (q p : ℝ) :
    EqOn (fun x => reading (M.full x q)) (fun x => reading (N.full x p)) D ↔
      M.pairs = N.pairs := by
  rw [← infinite_samples hd]
  unfold EqOn
  exact forall_congr' fun _ => forall_congr' fun hx => by
    dsimp only
    rw [M.full_reading (hd.1 hx), N.full_reading (hd.1 hx)]

theorem distinct_lengths (hd : Samples D) (N : Dynamics) (q p : ℝ) (n : ℕ) :
    ¬ EqOn (fun x => reading (M.finite x q n)) (fun x => reading (N.full x p)) D := by
  intro he
  apply distinct_samples hd (Inverse.segment M.pairs 0 n) N.pairs
  intro x hx
  rw [← M.finite_reading (hd.1 hx) q, ← N.full_reading (hd.1 hx) p]
  exact he hx

end TetraStereo.Engine.RingSaddle.Dynamics

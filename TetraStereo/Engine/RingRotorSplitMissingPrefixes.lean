import TetraStereo.Engine.RingRotorSplitMissingModel

/-!
# Gaussian information along two-parameter submodels

Take an arbitrary slope u for the change in position immediately before
the first thermostat, relative to the change in velocity. At each horizon
the original positions are an exact Gaussian experiment on this line.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing
open Launch Sampled Split GaussianBound

open Launch.FiniteShift

variable {S : Schedule Unit} {t : ℝ}

def slope (S : Schedule Unit) (u : ℝ) : Kicks Unit :=
  S.shift (state (line S u 1)) (state (0,0))

def strength (S : Schedule Unit) (u : ℝ) (n : ℕ) :=
  energy ((channels Unit n).restrict (slope S u))

theorem Matched.delta_line (h : Matched S t) (u d : ℝ) :
    S.delta (state (line S u d)) (state (0,0)) () = u*d := by
  simp only [Schedule.delta, Schedule.speed, state, line, h.free]
  ring

theorem Matched.head (h : Matched S t) (u d : ℝ) :
    S.shift (state (line S u d)) (state (0,0)) ((),0) =
    d * (vGain t + u / (S.b 0 * noiseV t)) := by
  rw [Schedule.shift]
  simp only [Schedule.gap, Schedule.delta, Schedule.speed, state, line, h.free, h.decay,
    h.noise, vGain, div_eq_mul_inv, mul_inv_rev]
  ring

theorem Matched.linear (h : Matched S t) (u d : ℝ) (i : Unit × ℕ) :
    S.shift (state (line S u d)) (state (0,0)) i = d * slope S u i := by
  rcases i with ⟨⟨⟩,_|k⟩
  · rw [slope,h.head,h.head,one_mul]
  · rw [slope,Schedule.shift_tail,Schedule.shift_tail,h.delta_line,h.delta_line]
    ring

theorem Matched.frame (h : Matched S t) (u : ℝ) (n : ℕ) :
    ∃ s, GaussianExperiment (fun d => S.frameLaw (state (line S u d)) n)
      s (strength S u n) := by
  let y := state (0,0)
  let a := (channels Unit n).restrict (slope S u)
  have hm (d : ℝ) : S.frameLaw (state (line S u d)) n =
      (FiniteShift.law a d).map (S.simulate y n) := by
    rw [S.frameLaw_shift _ y h.reg n]
    unfold FiniteShift.law
    congr 2
    funext w i
    simp only [FiniteShift.translate,Finset.restrict,y,a,one_mul,h.linear]
  simp_rw [hm]
  exact ⟨_,(FiniteShift.experiment a).transfer (S.measurable_simulate y h.reg n)
    ((measurable_score a).comp (S.measurable_innovations y h.reg n))
    (fun w => congrArg (FiniteShift.score a) (S.innovations_simulate y n w))⟩

def pack (q : Output) : Record := fun i => q i ()

def unpack (q : Record) : Output := fun i _ => q i

@[fun_prop] theorem pack_meas : Measurable pack := by unfold pack; fun_prop

@[fun_prop] theorem unpack_meas : Measurable unpack := by unfold unpack; fun_prop

def truncate (n : ℕ) (q : Fin n → Unit → ℝ) : Record :=
  fun i => if h : i < n then q ⟨i,h⟩ () else 0

@[fun_prop] theorem truncate_meas (n : ℕ) : Measurable (truncate n) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i < n
  · simp only [truncate, dif_pos hi]
    fun_prop
  · simp only [truncate, dif_neg hi]
    exact measurable_const

def stream (S : Schedule Unit) (u d : ℝ) := (record S (line S u d)).map pack

theorem Matched.stream_prob (h : Matched S t) (u d : ℝ) :
    IsProbabilityMeasure (stream S u d) := by
  haveI := h.prob (line S u d)
  exact Measure.isProbabilityMeasure_map pack_meas.aemeasurable

theorem stream_dominates (S : Schedule Unit) (u : ℝ) :
    dominates (stream S u) (fun d => record S (line S u d)) := by
  apply dominates.map unpack_meas
  intro d
  rw [stream, Measure.map_map unpack_meas pack_meas]
  exact Measure.map_id

theorem Matched.prefix (h : Matched S t) (u : ℝ) :
    ∃ s, prefixes (stream S u) s (strength S u) := by
  choose s hs using h.frame u
  refine ⟨fun n q => s n (frames n (unpack q)),fun n => ?_⟩
  have he (d : ℝ) : (stream S u d).map (cut n) =
      (S.frameLaw (state (line S u d)) n).map (truncate n) := by
    rw [stream,record,Schedule.frameLaw,Measure.map_map (cut_meas _) pack_meas,
      Measure.map_map (truncate_meas _) (measurable_frames _)]
    congr 1
  simp_rw [he]
  apply (hs n).transfer (truncate_meas _)
    ((hs n).meas.comp ((measurable_frames _).comp unpack_meas))
  intro q
  change s n (frames n (unpack (truncate n q))) = s n q
  congr 1
  funext i j
  simp [frames,unpack,truncate,i.isLt]

theorem strength_zero (S : Schedule Unit) (u : ℝ) : strength S u 0 = 0 := by
  haveI : IsEmpty ↥(channels Unit 0) := ⟨fun ⟨_,h⟩ => by simp [channels] at h⟩
  simp [strength,FiniteShift.energy]

theorem Matched.strength_succ (h : Matched S t) (u : ℝ) (n : ℕ) :
    strength S u (n+1) = (vGain t + u / (S.b 0 * noiseV t))^2 +
      (u / S.b 0)^2 * ∑ k ∈ Finset.range n, S.exposure () k ^ 2 := by
  have he : strength S u (n+1) = ∑ i ∈ channels Unit (n+1), slope S u i ^ 2 := by
    simpa [strength,FiniteShift.energy, Finset.restrict, ← Finset.univ_eq_attach] using
      Finset.sum_attach (channels Unit (n+1)) (fun i => slope S u i ^ 2)
  rw [he,channels,Finset.sum_product]
  simp only [Fintype.sum_unique, show (default : Unit) = () from rfl, Finset.sum_range_succ', slope,
    h.head, one_mul, Schedule.shift_tail, h.delta_line, mul_one, mul_pow, neg_sq]
  rw [add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

assert_kernel_only Matched.frame
assert_kernel_only Matched.prefix
assert_kernel_only Matched.strength_succ
assert_kernel_only stream_dominates
end TetraStereo.Engine.RingSaddle.Missing

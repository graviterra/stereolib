import TetraStereo.Engine.RingRotorSplitMissingSimulation

/-!
# Exact reduction to the pre-thermostat position and first thermal velocity

The reduced pair always generates the entire numerical record. On visible
tails it is also readable, hence the experiments are equivalent.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing
open Launch Sampled Split GaussianBound

variable {S : Schedule Unit} {t : ℝ}

def replace (p : ℝ × Kicks Unit) : Kicks Unit :=
  fun i => if i = ((),0) then p.1 else p.2 i

@[fun_prop] theorem replace_meas : Measurable replace := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i = ((),0) <;> simp only [replace,hi, if_true, if_false] <;> fun_prop

theorem refresh :
    (normal.prod (white (Unit × ℕ))).map replace = white (Unit × ℕ) := by
  apply Measure.eq_infinitePi
  intro s T hT
  let j : Unit × ℕ := ((),0)
  have he : replace ⁻¹' (Set.pi (↑s) T) =
      (if j ∈ s then T j else Set.univ) ×ˢ Set.pi (↑(s.erase j)) T := by
    ext p
    change (∀ i ∈ s, replace p i ∈ T i) ↔
      p.1 ∈ (if j ∈ s then T j else Set.univ) ∧ ∀ i ∈ s.erase j, p.2 i ∈ T i
    constructor
    · intro h
      constructor
      · split
        · simpa [replace,j] using h j ‹j ∈ s›
        · exact Set.mem_univ _
      · intro i hi
        obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hi
        simpa only [replace,if_neg (show i ≠ ((),0) from hne)] using h i hs
    · rintro ⟨ha,hb⟩ i hi
      by_cases h : i = j
      · subst i
        simpa [replace,hi,j] using ha
      · simpa only [replace,if_neg (show i ≠ ((),0) from h)] using hb i (Finset.mem_erase.mpr ⟨h,hi⟩)
  rw [Measure.map_apply replace_meas (MeasurableSet.pi (Finset.countable_toSet s)
    (fun i _ => hT i)), he, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ => hT _)]
  split
  · exact Finset.mul_prod_erase s (fun i => normal (T i)) ‹j ∈ s›
  · rw [Finset.erase_eq_of_notMem ‹j ∉ s›, measure_univ, one_mul]

def innovate (S : Schedule Unit) (t : ℝ) (p : (ℝ × ℝ) × Kicks Unit) : Kicks Unit
  | (_,0) => p.1.1 + p.1.2 / (S.b 0 * noiseV t)
  | (_,k+1) => S.exposure () k * (-(p.1.2 / S.b 0)) + p.2 ((),k+1)

@[fun_prop] theorem innovate_meas (S : Schedule Unit) (t : ℝ) : Measurable (innovate S t) := by
  apply measurable_pi_lambda
  rintro ⟨_,_|k⟩ <;> simp only [innovate] <;> fun_prop

theorem Matched.generate (h : Matched S t) : Dom (pair S t) (record S) := by
  let f := S.positions (state (0,0)) ∘ innovate S t
  have hf : Measurable f := (S.measurable_positions _ h.reg).comp (innovate_meas S t)
  apply (Dom.augment (pair S t) (white (Unit × ℕ))).trans
  apply Dom.map hf
  intro x
  have he (w : ℝ × Kicks Unit) :
      f ((vGain t*x.2 + w.1, theta S x), w.2) = S.positions (state x) (replace w) := by
    rw [S.replay (state x) (state (0,0))]
    apply congrArg (S.positions (state (0,0)))
    funext i
    rcases i with ⟨⟨⟩,_|k⟩
    · simp only [innovate, Pi.add_apply, replace,if_true, Schedule.shift_initial,
        Schedule.firstMean, Schedule.theta, Schedule.speed, state, h.free, h.decay,
        h.noise, theta, vGain, div_eq_mul_inv, mul_inv_rev]
      ring
    · simp only [innovate, Pi.add_apply, replace, Schedule.shift_tail,
        Schedule.delta, Schedule.speed, state, h.free, theta]
      simp
  have hp : pair S t x = normal.map (fun w => (vGain t*x.2 + w, theta S x)) := by
    rw [pair, ← channel_shift, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hm := Measure.map_prod_map normal (white (Unit × ℕ))
    (show Measurable (fun w : ℝ => (vGain t*x.2+w,theta S x)) by fun_prop) measurable_id
  rw [Measure.map_id] at hm
  rw [hp,hm,Measure.map_map hf (by fun_prop),record,Schedule.law]
  conv_rhs => rw [← refresh, Measure.map_map (S.measurable_positions _ h.reg) replace_meas]
  exact congrArg (fun f => (normal.prod (white (Unit × ℕ))).map f) (funext he)

theorem Matched.equivalent (h : Matched S t) (hv : S.visible ()) :
    Dom (record S) (pair S t) ∧ Dom (pair S t) (record S) :=
  ⟨h.read_pair hv, h.generate⟩

assert_kernel_only refresh
assert_kernel_only Matched.generate
assert_kernel_only Matched.equivalent
end TetraStereo.Engine.RingSaddle.Missing

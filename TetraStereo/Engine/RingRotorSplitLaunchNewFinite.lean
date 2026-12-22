import TetraStereo.Engine.RingRotorSplitLaunchNewGaussian
import TetraStereo.Engine.RingRotorExposure

/-!
# Optimal testing of two launches from the first N exact positions

The initial positions and velocities may both differ. Only the positions
after the first through N-th steps are observed. Both directions of the
finite innovation transform are causal, even with coupled measurable kicks.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Split

open MeasureTheory GaussianBound Launch.FiniteShift

variable {ι : Type}

def frames (N : ℕ) (q : ℕ → ι → ℝ) : Fin N → ι → ℝ := fun n => q n.val

private def pad {N : ℕ} (q : Fin N → ι → ℝ) : ℕ → ι → ℝ :=
  fun n => if h : n < N then q ⟨n, h⟩ else 0

@[fun_prop] theorem measurable_frames (N : ℕ) :
    Measurable (frames (ι := ι) N) :=
  measurable_pi_lambda _ fun n => measurable_pi_apply n.val

private theorem measurable_pad (N : ℕ) : Measurable (pad (ι := ι) (N := N)) := by
  refine measurable_pi_lambda _ fun n => ?_
  by_cases h : n < N
  · simpa only [pad, dif_pos h] using
      (measurable_pi_apply (X := fun _ : Fin N => ι → ℝ) ⟨n, h⟩)
  · simp only [pad, dif_neg h]
    exact measurable_const

/-- Physical axes at all bath times strictly before the horizon. -/
def channels (ι : Type) [Fintype ι] (N : ℕ) : Finset (ι × ℕ) :=
  Finset.univ ×ˢ Finset.range N

private theorem in_channels [Fintype ι] {N : ℕ} (t : ι × ℕ) :
    t ∈ channels ι N ↔ t.2 < N := by simp [channels]

private def fill [Fintype ι] (N : ℕ) (w : channels ι N → ℝ) : Kicks ι :=
  fun t => if h : t.2 < N then w ⟨t, (in_channels t).mpr h⟩ else 0

private theorem measurable_fill [Fintype ι] (N : ℕ) :
    Measurable (fill (ι := ι) N) := by
  refine measurable_pi_lambda _ fun t => ?_
  by_cases h : t.2 < N
  · simpa only [fill, dif_pos h] using
      (measurable_pi_apply (X := fun _ : channels ι N => ℝ) ⟨t, (in_channels t).mpr h⟩)
  · simp only [fill, dif_neg h]
    exact measurable_const

namespace Schedule

variable (S : Schedule ι) (x y : Phase ι)

def frameLaw (N : ℕ) := (S.law x).map (frames N)

private theorem same_orbit (w z : Kicks ι) (n : ℕ)
    (h : ∀ i k, k < n → w (i,k) = z (i,k)) :
    S.orbit x w n = S.orbit x z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit, orbit, ih (fun i k hk => h i k (by omega))]
    exact congrArg _ (funext fun i => h i n (by omega))

private theorem same_rewind (q r : ℕ → ι → ℝ) (n : ℕ)
    (h : ∀ k < n, q k = r k) :
    S.rewind x q n = S.rewind x r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rewind, rewind, ih (fun k hk => h k (by omega)), h n (by omega)]

variable [Fintype ι]

/-- Forward simulation with unused innovations set to zero. -/
def simulate (N : ℕ) (w : channels ι N → ℝ) : Fin N → ι → ℝ :=
  frames N (S.positions x (fill N w))

/-- Reconstruct the innovations under the reference launch x. -/
def innovations (N : ℕ) (q : Fin N → ι → ℝ) : channels ι N → ℝ :=
  (channels ι N).restrict (S.read x (pad q))

theorem measurable_simulate (hm : S.Regular) (N : ℕ) :
    Measurable (S.simulate x N) :=
  (measurable_frames N).comp ((S.measurable_positions x hm).comp (measurable_fill N))

theorem measurable_innovations (hm : S.Regular) (N : ℕ) :
    Measurable (S.innovations x N) :=
  (Finset.measurable_restrict _).comp ((S.measurable_read x hm).comp (measurable_pad N))

theorem simulate_restrict (N : ℕ) (w : Kicks ι) :
    S.simulate x N ((channels ι N).restrict w) = frames N (S.positions x w) := by
  funext n
  apply congrArg Prod.fst
  refine S.same_orbit x _ _ (n.val + 1) ?_
  intro i k hk
  have hn : k < N := by omega
  simp [fill, hn, Finset.restrict]

theorem innovations_frames (N : ℕ) (w : Kicks ι) :
    S.innovations x N (frames N (S.positions x w)) = (channels ι N).restrict w := by
  let q := S.positions x w
  let r := pad (frames N q)
  have h (k : ℕ) (hk : k < N) : r k = q k := by simp [r, pad, frames, hk]
  have he (k : ℕ) (hk : k ≤ N) : S.rewind x r k = S.rewind x q k :=
    S.same_rewind x r q k fun l hl => h l (by omega)
  funext t
  have ht := (in_channels t.val).mp t.property
  change S.read x r t.val = w t.val
  calc
    _ = S.read x q t.val := by
      rw [read, read, he _ ht.le, he _ ht, h _ ht]
    _ = _ := congrFun (S.recover x w) _

theorem innovations_simulate (N : ℕ) :
    Function.LeftInverse (S.innovations x N) (S.simulate x N) := by
  intro w
  unfold simulate
  rw [innovations_frames]
  funext i
  have hi := (in_channels i.val).mp i.property
  simp [Finset.restrict, fill, hi]

omit [Fintype ι] in
/-- Every proposed sequence of positions is reproduced by its reconstructed
innovations. No smoothness or invertibility of either kick is needed. -/
theorem positions_read (q : ℕ → ι → ℝ) : S.positions x (S.read x q) = q := by
  have hr (n : ℕ) : S.orbit x (S.read x q) n = S.rewind x q n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [orbit, ih]
      let u := S.rewind x q n
      have hv (i : ι) :
          S.decay i n * S.speed n u i + S.noise i n * S.read x q (i,n) =
            (q n i - u.1 i - S.a n * S.speed n u i) / S.b n := by
        simp only [read, rewind, u]
        have hn := S.hn i n
        field_simp
        ring
      have hq : (fun i => u.1 i + S.a n * S.speed n u i + S.b n *
          (S.decay i n * S.speed n u i + S.noise i n * S.read x q (i,n))) = q n := by
        funext i
        rw [hv]
        have hb := S.hb n
        field_simp
        ring
      unfold step
      dsimp only
      rw [hq, rewind]
      exact Prod.ext rfl (funext fun i => congrArg (· + S.after n (q n) i) (hv i))
  funext n
  rw [positions, hr, rewind]

theorem simulate_innovations (N : ℕ) :
    Function.RightInverse (S.innovations x N) (S.simulate x N) := by
  intro q
  unfold innovations
  rw [simulate_restrict, positions_read]
  funext i
  simp [frames, pad]

/-- The same measurable simulation represents the two laws, with a deterministic
translation of the independent Gaussian inputs for the second alternative. -/
theorem frameLaw_standard (hm : S.Regular) (N : ℕ) :
    S.frameLaw x N = (standard (channels ι N)).map (S.simulate x N) := by
  have hr : (white (ι × ℕ)).map (channels ι N).restrict = standard (channels ι N) :=
    Measure.infinitePi_map_restrict (fun _ : ι × ℕ => Launch.normal)
  rw [frameLaw, law, Measure.map_map (measurable_frames _) (S.measurable_positions x hm),
    ← hr, Measure.map_map (S.measurable_simulate x hm _) (Finset.measurable_restrict _)]
  exact congrArg (fun f => (white (ι × ℕ)).map f)
    (funext fun w => (S.simulate_restrict x N w).symm)

theorem frameLaw_shift (hm : S.Regular) (N : ℕ) :
    S.frameLaw x N = (Launch.FiniteShift.law ((channels ι N).restrict (S.shift x y)) 1).map
      (S.simulate y N) := by
  rw [frameLaw_standard _ _ hm, Launch.FiniteShift.law,
    Measure.map_map (S.measurable_simulate y hm _) (measurable_translate _ _)]
  refine congrArg (fun f => (standard (channels ι N)).map f) (funext fun w => ?_)
  change frames N (S.positions x (fill N w)) = _
  rw [S.replay x y, ← S.simulate_restrict y]
  apply congrArg (S.simulate y N)
  funext i
  have hi := (in_channels i.val).mp i.property
  simp [Finset.restrict, fill, hi, translate]

/-- Equal-prior and minimax optimal error, with an attained test and a lower
bound for every measurable randomized rule on the N recorded positions. -/
theorem frame_testing (hm : S.Regular) (N : ℕ) :
    Launch.OptimalError (S.frameLaw x N) (S.frameLaw y N)
      (Launch.normalCDF (-Real.sqrt (energy ((channels ι N).restrict (S.shift x y))) / 2)) := by
  let h := (channels ι N).restrict (S.shift x y)
  have e := (experiment h).transfer (S.measurable_simulate y hm N)
    ((measurable_score h).comp (S.measurable_innovations y hm N))
    (fun w => congrArg (score h) (S.innovations_simulate y N w))
  have ht := (e.testing 0 1).symm
  rw [S.frameLaw_shift x y hm, S.frameLaw_standard y hm]
  simpa only [law_zero, sub_zero, abs_one, neg_one_mul] using ht

/-- Position just before the launch thermostat. -/
def theta (i : ι) := x.1 i + S.a 0 * S.speed 0 x i

/-- Standardized first innovation mean. -/
def firstMean (i : ι) :=
  (S.decay i 0 * S.speed 0 x i + S.theta x i / S.b 0) / S.noise i 0

/-- Unsigned-product convention of the manuscript. Index k corresponds
to the innovation at time k+1, hence to the recorded position k+2. -/
def coefficient (i : ι) (k : ℕ) :=
  ((S.a (k+1) / S.b (k+1) + S.decay i (k+1)) / (S.b 0 * S.noise i (k+1))) *
    ∏ j ∈ Finset.range k, S.a (j+1) / S.b (j+1)

omit [Fintype ι] in
theorem shift_initial (i : ι) :
    S.shift x y (i,0) = S.firstMean x i - S.firstMean y i := by
  simp only [shift, gap, delta, firstMean, theta]
  ring

omit [Fintype ι] in
theorem shift_later (i : ι) (k : ℕ) :
    S.shift x y (i,k+1) = (-1)^(k+1) * S.coefficient i k * (S.theta x i - S.theta y i) := by
  rw [shift_tail, exposure, Finset.prod_neg]
  simp only [Finset.card_range, coefficient, theta, delta, pow_succ, div_eq_mul_inv,
    mul_inv_rev]
  ring

/-- Squared separation for one initial frame and N further observations. -/
def separationSq (N : ℕ) :=
  (∑ i, (S.firstMean x i - S.firstMean y i)^2) +
  ∑ i, (S.theta x i - S.theta y i)^2 * ∑ k ∈ Finset.range N, S.coefficient i k ^ 2

theorem energy_eq_separation (N : ℕ) :
    energy ((channels ι (N+1)).restrict (S.shift x y)) = S.separationSq x y N := by
  have he : energy ((channels ι (N+1)).restrict (S.shift x y)) =
      ∑ t ∈ channels ι (N+1), S.shift x y t ^ 2 := by
    simpa [energy, Finset.restrict, ← Finset.univ_eq_attach] using
      Finset.sum_attach (channels ι (N+1)) (fun t => S.shift x y t ^ 2)
  rw [he, channels, Finset.sum_product, separationSq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range_succ', shift_initial, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [shift_later, mul_pow, mul_pow, ← pow_mul, mul_comm (k+1), pow_mul]
  simp [mul_comm]

/-- The explicit error formula after Theorem 1.1, from the actual laws
of the first N+1 positions under arbitrary fixed launches. -/
theorem exact_position_error (hm : S.Regular) (N : ℕ) :
    Launch.OptimalError (S.frameLaw x (N+1)) (S.frameLaw y (N+1))
      (Launch.normalCDF (-Real.sqrt (S.separationSq x y N) / 2)) := by
  rw [← S.energy_eq_separation]
  exact S.frame_testing x y hm _

assert_kernel_only positions_read
assert_kernel_only simulate_restrict
assert_kernel_only innovations_frames
assert_kernel_only innovations_simulate
assert_kernel_only simulate_innovations
assert_kernel_only frameLaw_standard
assert_kernel_only frameLaw_shift
assert_kernel_only frame_testing
assert_kernel_only shift_initial
assert_kernel_only shift_later
assert_kernel_only energy_eq_separation
assert_kernel_only exact_position_error

end Schedule
end TetraStereo.Engine.RingSaddle.Split
end

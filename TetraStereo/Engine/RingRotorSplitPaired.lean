import TetraStereo.Engine.RingRotorSplitStream
import TetraStereo.Engine.RingRotorSplitPhysical

/-! # Simulation of two complete midpoint records from two independent launches
The proof works at the calibrated displacement variance and at every
smaller positive variance. A zero variance is allowed after the first step.
No noise from the target experiment is made available to the observer.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Filter Topology Set Bridge Mirror

theorem segment_map (s : ℕ → ℝ × ℝ) (i n : ℕ) :
    segment s i n = (List.range' i n).map s := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [segment, List.range'_succ, ih]

def timing (r e : ℕ → ℝ) (i : ℕ) := (r i, e i)
def symmetric (a t : ℝ) (r : ℕ → ℝ) (i : ℕ) := t * weight a (r i)
def smaller (a t : ℝ) (r : ℕ → ℝ) (i : ℕ) := t * ((1+a)^2 * (1+r i)^2 / 4)

theorem less_noise (a r : ℝ) {e f x : ℝ} (he : 0 ≤ e) (hf : e ≤ f) (hx : 0 ≤ x) :
    step a f r x ≤ step a e r x := by
  have hp := he.trans hf
  unfold step
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hf) (sq_nonneg (r+a+r*x))]

theorem precision_antitone (a : ℝ) (r : ℕ → ℝ) {e f : ℕ → ℝ}
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, e i ≤ f i) (i n : ℕ) :
    precision a (segment (timing r f) i n) ≤ precision a (segment (timing r e) i n) := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    have hx : 0 ≤ precision a (segment (timing r f) (i+1) n) :=
      precision_nonneg (segment_valid (fun k => (he k).trans (hf k)) _ _)
    exact (less_noise a (r i) (he i) (hf i) hx).trans (step_mono a (r i) (he i) hx (ih _))

variable {a t : ℝ} {r e : ℕ → ℝ}

theorem smaller_bound (ht : 0 < t) (a : ℝ) (r : ℕ → ℝ) (i : ℕ) :
    smaller a t r i ≤ symmetric a t r i := by
  unfold smaller symmetric weight
  apply mul_le_mul_of_nonneg_left _ ht.le
  nlinarith only [sq_nonneg ((1-a)*(1-r i))]

theorem smaller_pos (ht : 0 < t) (ha : 0 ≤ a) (hr : ∀ i, 0 < r i) (i : ℕ) :
    0 < smaller a t r i := by
  have := hr i
  unfold smaller
  positivity

theorem symmetric_prefix (a t : ℝ) (r : ℕ → ℝ) (n : ℕ) :
    precision a (segment (timing r (symmetric a t r)) 0 n) = value a t r n := by
  have hm : segment (timing r (symmetric a t r)) 0 n =
      (initial r n).map (fun v => (v,t*weight a v)) := by
    rw [segment_map, initial, List.range_eq_range', List.map_map]
    rfl
  rw [hm, value]
  generalize initial r n = l
  induction l with
  | nil => rfl
  | cons u l ih => simp [precision, pair, ih]


namespace Scheme
variable (M : Scheme) (q : ℝ)

theorem symmetric_full (ha : 0 ≤ M.a) (hlt : M.a < 1) (ht : 0 < t) (hr : ∀ i, 0 < r i) :
    ∃ S, GaussianExperiment (M.full (timing r (symmetric M.a t r)) q) S
      (total M.a t r) := by
  refine ⟨_, M.infinite _ q (fun i => (epos ha ht (hr i)).le) (epos ha ht (hr 0)) ?_⟩
  simp only [symmetric_prefix]
  exact converges ha hlt ht hr

theorem lower_noise_full (ha : 0 ≤ M.a) (hlt : M.a < 1) (ht : 0 < t) (hr : ∀ i, 0 < r i)
    (he : ∀ i, 0 ≤ e i) (h₀ : 0 < e 0) (hf : ∀ i, e i ≤ symmetric M.a t r i) :
    ∃ J ≥ total M.a t r, ∃ S, GaussianExperiment (M.full (timing r e) q) S J := by
  have hs : ∀ i, 0 ≤ (timing r e i).2 := he
  obtain ⟨J,_,hj⟩ := (backward M q 0 hs).2.2 h₀
  simp only [M.information_eq (segment_valid hs _ _)] at hj
  refine ⟨J, ?_, _, M.infinite _ q hs h₀ hj⟩
  apply le_of_tendsto_of_tendsto' (converges ha hlt ht hr) hj
  intro n
  rw [← symmetric_prefix]
  exact precision_antitone M.a r he hf 0 n

def mid (t : ℝ) := M.full (timing (fun _ => 1) (symmetric M.a t (fun _ => 1))) q

/-- The simulation kernel may depend on the known forces and timing, never
on the common unknown launch. The schemes can have separate drift scales. -/
theorem paired (N H : Scheme) (hna : N.a = M.a) (hha : H.a = M.a)
    (ha : 0 ≤ M.a) (hlt : M.a < 1) (ht : 0 < t) (hr : ∀ i, 0 < r i)
    {f : ℕ → ℝ} (he : ∀ i, 0 ≤ e i) (he₀ : 0 < e 0) (eh : ∀ i, e i ≤ symmetric M.a t r i)
    (hf : ∀ i, 0 ≤ f i) (hf₀ : 0 < f 0) (fh : ∀ i, f i ≤ symmetric M.a t (dual r) i) :
    dominates (fun d => (M.full (timing r e) q d).prod (N.full (timing (dual r) f) q d))
      (fun d => (H.mid q t d).prod (H.mid q t d)) := by
  obtain ⟨_,hi,_,h₁⟩ := M.lower_noise_full q ha hlt ht hr he he₀ eh
  obtain ⟨_,hj,_,h₂⟩ := N.lower_noise_full q (by rwa [hna]) (by rwa [hna]) ht
    (dual_pos hr) hf hf₀ (by rwa [hna])
  obtain ⟨_,hm⟩ := H.symmetric_full q (by rwa [hha]) (by rwa [hha]) ht
    (r := fun _ => 1) (fun _ => one_pos)
  apply (h₁.independent h₂).compare (hm.independent hm)
  rw [hna] at hj
  rw [hha, ← two_mul]
  exact (pair_dominates ha hlt ht hr).trans (add_le_add hi hj)

end Scheme
end TetraStereo.Engine.RingSaddle.Launch

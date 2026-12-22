import TetraStereo.Engine.RingRotorSplitExitRate
import Mathlib.Probability.Process.Filtration

/-!
# Online information and the discrete energy of a growing range

The filtration can contain auxiliary randomness. Each increment has to
be independent of every scalar observation available just before it.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

structure Online (μ : Measure Ω) (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (K v : ℝ) : Prop extends Clock μ X K v where
  adapted : ∀ n, Measurable[ℱ (n+1)] (X n)
  fresh : ∀ n, ∀ Y : Ω → ℝ, Measurable[ℱ n] Y → IndepFun Y (X n) μ
  square : ∀ n, (∫ ω, (X n ω)^2 ∂μ) = v

def Rule (ℱ : Filtration ℕ m) (V : Ω → ℕ) :=
  ∀ n, MeasurableSet[ℱ n] {ω | V ω ≤ n}

def pos (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := walk (fun i => X i ω) n
def high (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n+1, ω => max (high X n ω) (pos X (n+1) ω)
def low (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n+1, ω => min (low X n ω) (pos X (n+1) ω)

def span (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := high X n ω - low X n ω
def energy (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  (pos X n ω - low X n ω)^2 + (high X n ω - pos X n ω)^2
def slope (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  2*((pos X n ω - low X n ω) - (high X n ω - pos X n ω))

omit [MeasurableSpace Ω] in
theorem pos_step (n : ℕ) (ω : Ω) : pos X (n+1) ω = pos X n ω + X n ω :=
  walk_step _ n

omit [MeasurableSpace Ω] in
theorem pos_zero (ω : Ω) : pos X 0 ω = 0 := by simp [pos,walk,word]

omit [MeasurableSpace Ω] in
theorem span_mono (ω : Ω) : Monotone (fun n => span X n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [span,high,low]
  exact sub_le_sub (le_max_left _ _) (min_le_left _ _)

omit [MeasurableSpace Ω] in
theorem inside (ω : Ω) {j n : ℕ} (hj : j ≤ n) :
    pos X j ω ∈ Icc (low X n ω) (high X n ω) := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hj,pos_zero]; exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    rw [high,low]
    rcases Nat.eq_or_lt_of_le hj with rfl | h
    · exact ⟨min_le_right _ _,le_max_right _ _⟩
    have hm := ih (Nat.le_of_lt_succ h)
    exact ⟨(min_le_left _ _).trans hm.1,hm.2.trans (le_max_left _ _)⟩

theorem Online.pos_seen (H : Online μ ℱ X K v) (n : ℕ) : Measurable[ℱ n] (pos X n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp_rw [show pos X (n+1) = fun ω => pos X n ω + X n ω by funext; exact pos_step _ _]
    exact (ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl).add (H.adapted n)

theorem Online.extrema (H : Online μ ℱ X K v) (n : ℕ) :
    Measurable[ℱ n] (low X n) ∧ Measurable[ℱ n] (high X n) := by
  induction n with
  | zero => exact ⟨measurable_const,measurable_const⟩
  | succ n ih =>
    exact ⟨(ih.1.mono (ℱ.mono (Nat.le_succ n)) le_rfl).min (H.pos_seen _),
           (ih.2.mono (ℱ.mono (Nat.le_succ n)) le_rfl).max (H.pos_seen _)⟩

theorem Online.span_seen (H : Online μ ℱ X K v) (n : ℕ) : Measurable[ℱ n] (span X n) :=
  (H.extrema n).2.sub (H.extrema n).1

theorem Online.slope_seen (H : Online μ ℱ X K v) (n : ℕ) : Measurable[ℱ n] (slope X n) :=
  measurable_const.mul (((H.pos_seen n).sub (H.extrema n).1).sub
    ((H.extrema n).2.sub (H.pos_seen n)))

omit [MeasurableSpace Ω] in
theorem slope_le (ω : Ω) (n : ℕ) : |slope X n ω| ≤ 2*span X n ω := by
  obtain ⟨hl,hu⟩ := inside (X := X) ω (le_refl n)
  unfold slope span
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [MeasurableSpace Ω] in
theorem increment_energy (ω : Ω) (n : ℕ) :
    energy X (n+1) ω ≤ energy X n ω + slope X n ω * X n ω + 2*(X n ω)^2 := by
  obtain ⟨hl,hu⟩ := inside (X := X) ω (le_refl n)
  unfold energy slope
  rw [low,high,pos_step]
  rcases le_total (pos X n ω + X n ω) (low X n ω) with h|h
  · rw [min_eq_right h,max_eq_left (h.trans (hl.trans hu))]
    nlinarith only [sq_nonneg (pos X n ω + X n ω - low X n ω)]
  rw [min_eq_left h]
  rcases le_total (pos X n ω + X n ω) (high X n ω) with g|g
  · rw [max_eq_left g]; exact le_of_eq (by ring)
  rw [max_eq_right g]
  nlinarith only [sq_nonneg (high X n ω - pos X n ω - X n ω)]

omit [MeasurableSpace Ω] in
theorem crossing (ω : Ω) (n : ℕ) (h : span X n ω < r) (g : r ≤ span X (n+1) ω) :
    energy X (n+1) ω = span X (n+1) ω ^ 2 := by
  unfold energy span at *
  rw [low,high] at g ⊢
  rcases le_total (pos X (n+1) ω) (low X n ω) with hu|hu
  · rw [min_eq_right hu]; ring
  rcases le_total (high X n ω) (pos X (n+1) ω) with hl|hl
  · rw [max_eq_right hl]; ring
  rw [min_eq_left hu,max_eq_left hl] at g
  exact False.elim (h.not_ge g)

assert_kernel_only increment_energy
assert_kernel_only crossing
end TetraStereo.Engine.RingSaddle.Depth

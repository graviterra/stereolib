import TetraStereo.Engine.RingRotorSplitMatrixNoisyDirection

/-! # Independent displacements and coupled force fields

Rows are indexed first by physical coordinate, then by time. A finite record
starts at q₁ and is padded by zeros. The force-removal maps leave an unused
tail unchanged so they are inverse on the entire record space.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {ι T A : Type}

def head (y : ι → ℕ → T) (i : ι) := y i 0
def tail (y : ι → ℕ → T) (i : ι) := rest (y i)
def prepend (p : ι → T) (y : ι → ℕ → T) (i : ι) := push (p i) (y i)

theorem head_prepend (p : ι → T) (y : ι → ℕ → T) : head (prepend p y) = p := rfl
theorem tail_prepend (p : ι → T) (y : ι → ℕ → T) : tail (prepend p y) = y := rfl

theorem prepend_head (y : ι → ℕ → T) : prepend (head y) (tail y) = y := by
  funext i n
  cases n <;> rfl

@[fun_prop] theorem head_meas [MeasurableSpace T] : Measurable (head (ι := ι) (T := T)) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply 0).comp (measurable_pi_apply i)

@[fun_prop] theorem tail_meas [MeasurableSpace T] : Measurable (tail (ι := ι) (T := T)) :=
  measurable_pi_lambda _ fun i => rest_meas.comp (measurable_pi_apply i)

@[fun_prop] theorem prepend_meas [MeasurableSpace T] [MeasurableSpace A]
    {p : A → ι → T} {y : A → ι → ℕ → T} (hp : Measurable p) (hy : Measurable y) :
    Measurable (fun x => prepend (p x) (y x)) :=
  measurable_pi_lambda _ fun i =>
    push_meas ((measurable_pi_apply i).comp hp) ((measurable_pi_apply i).comp hy)

/-- Each kick at a coordinate may depend on the entire position vector. -/
structure Coupled (ι : Type) where
  a : ℝ
  σ : ℝ
  b : ℕ → ℝ
  f : ℕ → (ι → ℝ) → (ι → ℝ)
  g : ℕ → (ι → ℝ) → (ι → ℝ)
  σpos : 0 < σ
  bpos : ∀ i, 0 < b i
  fmeas : ∀ i, Measurable (f i)
  gmeas : ∀ i, Measurable (g i)

namespace Coupled
variable (M : Coupled ι)

def trajectory : Schedule → ℕ → (ι → ℝ) → (ι → ℝ) → (ι → Bath) → (ι → Record)
  | [], _, _, _, _ => 0
  | (r,e)::xs, n, q, v, ω =>
    let w := v + M.f n q
    let t := fun i => M.a * w i + M.σ * (ω i 0).1
    let p := fun i => q i + r * M.b n * w i + M.b n * t i +
      M.b n * M.σ * Real.sqrt e * (ω i 0).2
    prepend p (trajectory xs (n+1) p (t + M.g n p) (tail ω))

def advance (n : ℕ) (c p : ι → ℝ) (i : ι) :=
  M.a * c i + M.g n p i + M.f (n+1) p i

def next (n : ℕ) (r : ℝ) (q c y : ι → ℝ) (i : ι) :=
  q i + M.b n * (M.σ * y i + (r + M.a) * c i)

def free (n : ℕ) (r : ℝ) (q c p : ι → ℝ) (i : ι) :=
  ((p i - q i) / M.b n - (r + M.a) * c i) / M.σ

def restore : Schedule → ℕ → (ι → ℝ) → (ι → ℝ) → (ι → Record) → (ι → Record)
  | [], _, _, _, y => y
  | (r,_)::xs, n, q, c, y =>
    let p := M.next n r q c (head y)
    prepend p (restore xs (n+1) p (M.advance n c p) (tail y))

def adjust : Schedule → ℕ → (ι → ℝ) → (ι → ℝ) → (ι → Record) → (ι → Record)
  | [], _, _, _, y => y
  | (r,_)::xs, n, q, c, y =>
    prepend (M.free n r q c (head y)) (adjust xs (n+1) (head y)
      (M.advance n c (head y)) (tail y))

end Coupled

assert_kernel_only prepend_head
assert_kernel_only prepend_meas

end TetraStereo.Engine.RingSaddle.Launch.Parallel

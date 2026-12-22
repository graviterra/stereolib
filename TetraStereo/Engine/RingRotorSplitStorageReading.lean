import TetraStereo.Engine.RingRotorSplitStorageAverage

/-! # Bounded reporting errors at finite weighted width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} (S : Schedule ι) (i : ι)

def damp (n : ℕ) := S.b (n+1) * S.decay i (n+1) / S.a (n+1)
def amplitudeCell (n : ℕ) := (1 + damp S i n) * scale S (n+1)
def size (n : ℕ) := S.b (n+1) * S.noise i (n+1)
def load (n : ℕ) := amplitudeCell S i n / size S i n

def readoutCell (q : Record ι) (n : ℕ) :=
  (q (n+1) i + damp S i n * q n i) / amplitudeCell S i n -
  ∑ j ∈ range (n+1), term S j (q j) i

def correction (q r : Record ι) (n : ℕ) := term S n (q n) - term S n (r n)

def localError (q r : Record ι) (n : ℕ) :=
  (r (n+1) i - q (n+1) i + damp S i n * (r n i - q n i)) / amplitudeCell S i n

lemma amplitude_ne (ha : ∀ n, S.a n ≠ 0) (hd : ∀ n, 0 ≤ damp S i n) (n : ℕ) :
    amplitudeCell S i n ≠ 0 :=
  mul_ne_zero (by have := hd n; positivity) (scale_ne S ha _)

lemma measured_exact (ha : ∀ n, S.a n ≠ 0) (hd : ∀ n, 0 ≤ damp S i n)
    (u : Phase ι) (w : Kicks ι) (n : ℕ) :
    load S i n * readoutCell S i (S.positions u w) n = load S i n * mid S 0 u i + w (i,n+1) := by
  have hs : size S i n ≠ 0 := mul_ne_zero (S.hb _) (S.hn _ _)
  have he : S.positions u w (n+1) i + damp S i n * S.positions u w n i =
      amplitudeCell S i n * (mid S 0 u i +
        ∑ j ∈ range (n+1), term S j (S.positions u w j) i) + size S i n * w (i,n+1) := by
    rw [pos_next S u ha,expansion S u ha]
    unfold amplitudeCell size damp
    ring
  rw [readoutCell,he,load]
  have hp := amplitude_ne S i ha hd n
  field_simp
  ring

lemma measured_error (q r : Record ι) (n : ℕ) :
    readoutCell S i r n = readoutCell S i q n +
      (∑ j ∈ range (n+1), correction S q r j i) + localError S i q r n := by
  simp only [readoutCell,correction,Pi.sub_apply,sum_sub_distrib,localError]
  ring

theorem measured_report (ha : ∀ n, S.a n ≠ 0) (hd : ∀ n, 0 ≤ damp S i n)
    (u : Phase ι) (w : Kicks ι) (r : Record ι) (n : ℕ) :
    load S i n * readoutCell S i r n = load S i n *
      (mid S 0 u i + (∑ j ∈ range (n+1), correction S (S.positions u w) r j i) +
      localError S i (S.positions u w) r n) + w (i,n+1) := by
  rw [measured_error S i (S.positions u w) r n,mul_add,mul_add,
    measured_exact S i ha hd]
  ring

lemma cell_meas (hm : S.Regular) :
    Measurable (fun r : Record ι => fun n => load S i n * readoutCell S i r n) := by
  have h (j : ℕ) : Measurable (fun r : Record ι => term S j (r j) i) := by
    have h₁ := hm.1 (j+1)
    have h₂ := hm.2 j
    unfold term frame
    fun_prop
  refine measurable_pi_lambda _ fun n => measurable_const.mul ?_
  unfold readoutCell
  exact Measurable.sub (by fun_prop) (Finset.measurable_sum _ fun j _ => h j)

assert_kernel_only measured_report
assert_kernel_only cell_meas
end TetraStereo.Engine.RingSaddle.Split.Storage

import TetraStereo.Engine.RingRotorSplitStorageForce

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} (S : Schedule ι) (u : Phase ι)

/-- Row zero here is the first saved position, so frame j in the paper uses n=j-1. -/
def frame (n : ℕ) (q : ι → ℝ) (i : ι) :=
  (1 + S.a (n+1)/S.b n)*q i + S.a (n+1)*(S.after n q i + S.before (n+1) q i)

def scale (n : ℕ) := ∏ k ∈ Finset.range n, -(S.a (k+1)/S.b k)

def term (n : ℕ) (q : ι → ℝ) (i : ι) := frame S n q i / scale S (n+1)

def mid (n : ℕ) (x : Phase ι) (i : ι) := x.1 i + S.a n * S.speed n x i

def level (z : ι → ℝ) : Phase ι := (z,-(S.before 0 z))

lemma mid_level (z : ι → ℝ) : mid S 0 (level S z) = z := by
  funext i
  simp [level,mid,Schedule.speed]

lemma mid_next (w : Kicks ι) (n : ℕ) (i : ι) :
    mid S (n+1) (S.orbit u w (n+1)) i = frame S n (S.positions u w n) i +
      -(S.a (n+1)/S.b n) * mid S n (S.orbit u w n) i := by
  have hb := S.hb n
  unfold mid frame
  simp only [Schedule.speed, Schedule.positions,Schedule.orbit,Schedule.step]
  field_simp
  ring

lemma scale_ne (ha : ∀ n, S.a n ≠ 0) (n : ℕ) : scale S n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => neg_ne_zero.mpr (div_ne_zero (ha _) (S.hb _))

theorem expansion (ha : ∀ n, S.a n ≠ 0) (w : Kicks ι) (n : ℕ) (i : ι) :
    mid S n (S.orbit u w n) i = scale S n *
      (mid S 0 u i + ∑ j ∈ Finset.range n, term S j (S.positions u w j) i) := by
  induction n with
  | zero => simp [Schedule.orbit,scale]
  | succ n ih =>
    rw [mid_next,ih, Finset.sum_range_succ,← add_assoc,mul_add (scale S (n+1))]
    simp only [term]
    rw [mul_div_cancel₀ _ (scale_ne S ha (n+1))]
    rw [show scale S (n+1) = scale S n * -(S.a (n+1)/S.b n) from Finset.prod_range_succ _ _]
    ring

lemma pos_next (ha : ∀ n, S.a n ≠ 0) (w : Kicks ι) (n : ℕ) (i : ι) :
    S.positions u w (n+1) i =
      mid S (n+1) (S.orbit u w (n+1)) i +
      S.b (n+1) * (S.decay i (n+1) *
        ((mid S (n+1) (S.orbit u w (n+1)) i - S.positions u w n i) / S.a (n+1)) +
        S.noise i (n+1) * w (i,n+1)) := by
  have ha' := ha (n+1)
  simp only [Schedule.positions,mid,Schedule.orbit,Schedule.step]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ha']

def erase (E : Finset ℕ) (q : Record ι) (n : ℕ) : ι → ℝ := if n ∈ E then 0 else q n

def mask (E : Finset ℕ) (w : Kicks ι) (t : ι × ℕ) : ℝ := if t.2 ∈ E then 0 else w t

def residue (E : Finset ℕ) (w : Kicks ι) (i : ι) :=
  mid S 0 u i + ∑ j ∈ E, term S j (unpack w j) i

def adjust (E : Finset ℕ) (z : ι → ℝ) (i : ι) := z i - ∑ j ∈ E, term S j 0 i

lemma balance (E : Finset ℕ) (n : ℕ) (h : E ⊆ Finset.range n) (q : Record ι)
    (w : Kicks ι) (he : ∀ j ∈ E, q j = unpack w j) (i : ι) :
    adjust S E (residue S u E w) i + ∑ j ∈ Finset.range n, term S j (erase E q j) i =
    mid S 0 u i + ∑ j ∈ Finset.range n, term S j (q j) i := by
  have hd : ∑ j ∈ Finset.range n, (term S j (q j) i - term S j (erase E q j) i) =
      ∑ j ∈ E, (term S j (unpack w j) i - term S j 0 i) := by
    rw [← Finset.sum_subset h (f := fun j => term S j (q j) i - term S j (erase E q j) i)
      (fun j _ hj => by simp [erase,hj])]
    exact Finset.sum_congr rfl fun j hj => by simp [he _ hj,erase,hj]
  simp only [Finset.sum_sub_distrib] at hd
  unfold adjust residue
  linarith

assert_kernel_only expansion
assert_kernel_only pos_next
assert_kernel_only balance
end TetraStereo.Engine.RingSaddle.Split.Storage

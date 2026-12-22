import TetraStereo.Engine.RingRotorSplitTestingStream

/-! # One positive added variance suffices at any finite index
The zero-variance alternative uses a series with the empty product at
index zero. No lower bound on the velocity multiplier or ratios is used. -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory Bridge Filter Topology Set Finset

variable {s : ℕ → ℝ × ℝ}

theorem one_step (hs : ∀ i, 0 ≤ (s i).2) (a : ℝ) (i k : ℕ) (hk : 0 < (s (i+k)).2) :
    ∃ C, ∀ n, precision a (segment s i n) ≤ C := by
  induction k generalizing i with
  | zero =>
    refine ⟨a^2+(s i).1^2/(s i).2, fun n => ?_⟩
    cases n with
    | zero => simp only [segment, precision]; positivity
    | succ n =>
      have hc := (step_minimum a (s i).1 1 hk (precision_nonneg (a := a)
        (segment_valid hs (i+1) n))).2 (Set.mem_range_self 0)
      change step a (s i).2 (s i).1 _ ≤ _
      simpa [cost] using hc
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih (i+1) (by rwa [show i+1+k=i+(k+1) by omega])
    refine ⟨step a (s i).2 (s i).1 C,fun n => ?_⟩
    cases n with
    | zero =>
      have hc : 0 ≤ C := hC 0
      have he := hs i
      simp only [segment, precision, step]
      positivity
    | succ n => exact step_mono a _ (hs i) (precision_nonneg (segment_valid hs _ _)) (hC n)

def term (a : ℝ) (s : ℕ → ℝ × ℝ) (i n : ℕ) :=
  (((s (i+n)).1+a) * ∏ j ∈ Finset.range n, (s (i+j)).1)^2

theorem term_step (a : ℝ) (i n : ℕ) :
    term a s i (n+1) = (s i).1^2 * term a s (i+1) n := by
  unfold term
  rw [prod_range_succ']
  rw [Nat.add_zero, show i+(n+1)=i+1+n by omega]
  have he : (∏ j ∈ Finset.range n, (s (i+(j+1))).1) = ∏ j ∈ Finset.range n, (s (i+1+j)).1 := by
    apply Finset.prod_congr rfl
    intro j _
    rw [show i+(j+1)=i+1+j by omega]
  rw [he]
  simp only [mul_pow]
  ac_rfl

theorem noiseless (h : ∀ i, (s i).2 = 0) (a : ℝ) (i n : ℕ) :
    precision a (segment s i n) = ∑ k ∈ Finset.range n, term a s i k := by
  induction n generalizing i with
  | zero => simp [precision, segment]
  | succ n ih =>
    change step a (s i).2 (s i).1 (precision a (segment s (i+1) n)) = _
    rw [h, step_zero, ih, sum_range_succ']
    simp only [term_step, ← Finset.mul_sum]
    rw [add_comm]
    simp [term]


def visible (a : ℝ) (s : ℕ → ℝ × ℝ) :=
  (∀ i, (s i).2 = 0) ∧ ¬ Summable (term a s 0)

theorem unbounded_iff (hs : ∀ i, 0 ≤ (s i).2) (a : ℝ) :
    (∀ b, ∃ n, b ≤ precision a (segment s 0 n)) ↔ visible a s := by
  constructor
  · intro hu
    have hz : ∀ i, (s i).2 = 0 := by
      intro i
      by_contra hn
      obtain ⟨C,hC⟩ := one_step hs a 0 i (by simpa using (hs i).lt_of_ne (Ne.symm hn))
      obtain ⟨n,h⟩ := hu (C+1)
      linarith [hC n]
    refine ⟨hz, fun he => ?_⟩
    obtain ⟨n,h⟩ := hu ((∑' k, term a s 0 k) + 1)
    rw [noiseless hz] at h
    have hh := he.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _)
    exact (not_lt_of_ge (h.trans hh)) (lt_add_one _)
  · rintro ⟨hz,hn⟩ b
    by_contra! hb
    apply hn
    exact summable_of_sum_range_le (fun n => sq_nonneg _) (fun n => by
      rw [← noiseless hz]; exact (hb n).le)

end TetraStereo.Engine.RingSaddle.Launch

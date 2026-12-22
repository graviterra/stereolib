import TetraStereo.Engine.RingRotorSplitBiasNewBinaryWalk

/-! # A deterministic embedded prefix covers every range before its final sample -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open SplitExit Extrema
variable {N M : ℕ} {α L c : ℝ} {w : Word N} {f : ℝ → ℝ} {τ : ℕ → ℝ}

/-- A finite embedding only requires the stopped sample values and a bound
on each between-sample excursion. No hitting-time regularity is required. -/
structure Embedded (w : Word N) (L : ℝ) (M : ℕ) (f : ℝ → ℝ) (τ : ℕ → ℝ) : Prop where
  start : τ 0 = 0
  order : MonotoneOn τ (Iic M)
  sample : ∀ j ≤ M, height w j = L*f (τ j)
  swing : ∀ j < M, ∀ s ∈ Icc (τ j) (τ (j+1)), |L*f s - height w j| ≤ 1

theorem bracket {k : ℕ} {s : ℝ} (h₀ : τ 0 = 0) (hk : 0 < k)
    (hs : s ∈ Icc 0 (τ k)) :
    ∃ i < k, s ∈ Icc (τ i) (τ (i+1)) := by
  classical
  have he : ∃ i : ℕ, s ≤ τ (i+1) :=
    ⟨k-1,by rw [Nat.sub_add_cancel hk]; exact hs.2⟩
  have hl : Nat.find he ≤ k-1 :=
    Nat.find_min' he (by rw [Nat.sub_add_cancel hk]; exact hs.2)
  refine ⟨Nat.find he,by omega,?_,Nat.find_spec he⟩
  by_cases h : Nat.find he = 0
  · rw [h,h₀]; exact hs.1
  have hu := Nat.find_min he (show Nat.find he-1 < Nat.find he by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ Nat.find he by omega)] at hu
  exact (lt_of_not_ge hu).le

theorem Embedded.next (h : Embedded w L M f τ) {j : ℕ} (hj : j < M)
    {s : ℝ} (hs : s ∈ Icc (τ j) (τ (j+1))) :
    |L*f s - height w (j+1)| ≤ 2 := by
  have ha := h.swing j hj _ hs
  have hb := h.swing j hj (τ (j+1))
    ⟨h.order (show j ∈ Iic M from hj.le) (show j+1 ∈ Iic M from hj) (by omega),le_rfl⟩
  rw [← h.sample _ hj,abs_sub_comm] at hb
  exact (abs_sub_le _ (height w j) _).trans (by linarith)

theorem Embedded.span (h : Embedded w L M f τ) (hL : 0 < L) (hM : 0 < M)
    (hf : Path f) (ht : hit f c ≤ τ M) :
    ∃ k ≤ M, Response.Clock.Span (height w) k (L*high f c) (L*low f c) 2 := by
  obtain ⟨n,hn,hn₁,hn₂⟩ := bracket h.start hM (show hit f c ∈ Icc 0 (τ M)
    from ⟨hf.hit_nonneg c,ht⟩)
  have hb (s : ℝ) (hs : s ∈ Icc 0 (hit f c)) :
      ∃ i < n+1, |L*f s - height w (i+1)| ≤ 2 := by
    obtain ⟨i,hi,hsi⟩ := bracket h.start (Nat.succ_pos n) (show s ∈ Icc 0 (τ (n+1))
      from ⟨hs.1,hs.2.trans hn₂⟩)
    exact ⟨i,hi,h.next (by omega) hsi⟩
  refine ⟨n+1,hn,?_,?_,?_⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi'
    · have he := abs_le.mp (h.next hn ⟨hn₁,hn₂⟩)
      have hh : hit f c ∈ Icc 0 (hit f c) := ⟨hf.hit_nonneg c,le_rfl⟩
      constructor <;> linarith [he.1,he.2,mul_le_mul_of_nonneg_left (hf.le_high hh) hL.le,
        mul_le_mul_of_nonneg_left (hf.low_le hh) hL.le]
    have hv : τ i ∈ Icc 0 (hit f c) := by
      have hiM : i ∈ Iic M := show i ≤ M by omega
      exact ⟨h.start ▸ h.order (show 0 ∈ Iic M from Nat.zero_le _) hiM (Nat.zero_le _),
        (h.order hiM (show n ∈ Iic M from hn.le) (by omega)).trans hn₁⟩
    rw [h.sample i (by omega)]
    constructor <;> linarith [mul_le_mul_of_nonneg_left (hf.le_high hv) hL.le,
      mul_le_mul_of_nonneg_left (hf.low_le hv) hL.le]
  · obtain ⟨s,hs,he⟩ := hf.high_attained c
    obtain ⟨i,hi,hb'⟩ := hb s hs
    rw [he] at hb'
    exact ⟨i,hi,by linarith [(abs_le.mp hb').2]⟩
  · obtain ⟨s,hs,he⟩ := hf.low_attained c
    obtain ⟨i,hi,hb'⟩ := hb s hs
    rw [he] at hb'
    exact ⟨i,hi,by linarith [(abs_le.mp hb').1]⟩

assert_kernel_only Embedded.span
end Panel
end TetraStereo.Engine.RingSaddle.Wiener

import TetraStereo.Engine.RingRotorSplitResolutionDecode
import TetraStereo.Engine.RingRotorSplitResolutionLimit

/-! # Exact resolution of the finite drift experiment -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Resolution

open Wiener Inverse

def binaryRow (α : ℝ) (hα : 0 < α) (u : Bool) : Pair :=
  ⟨exp (if u then 1 else -1),α,exp_pos _,hα⟩

def binaryList (α : ℝ) (hα : 0 < α) {n : ℕ} (w : Word n) : List Pair :=
  List.ofFn (fun i => binaryRow α hα (w i))

theorem binary_inj (α : ℝ) (hα : 0 < α) (n : ℕ) :
    Function.Injective (binaryList α hα (n := n)) := by
  intro v w h
  have he := List.ofFn_injective h
  funext i
  have hh := Real.exp_injective (congrArg Pair.u (congrFun he i))
  change (if v i then (1:ℝ) else -1) = (if w i then (1:ℝ) else -1) at hh
  cases hv : v i <;> cases hw : w i <;> simp [hv,hw] at hh ⊢ <;> linarith

def single (α : ℝ) (hα : 0 < α) (L c : ℝ) {n : ℕ} (w : Word n) :=
  energyReading L c (binaryList α hα w)

theorem generic_binary (α : ℝ) (hα : 0 < α) (N : ℕ → ℕ) (hn : ∀ n, 0 < N n)
    (L : ℕ → ℝ) (hl : ∀ n, 0 < L n) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ c ∉ S, ∀ n,
      Function.Injective (single α hα (L n) c (n := N n)) := by
  have ch : Channel (binaryRow α hα false) (binaryRow α hα true) (1/α) := by
    constructor
    · rfl
    · exact div_lt_div_of_pos_right (exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0)) hα
    · exact div_lt_div_of_pos_right (one_lt_exp_iff.mpr zero_lt_one) hα
  refine generic_reading ch (ι := fun n => Word (N n)) (fun _ w => binaryList α hα w)
    ?_ (fun _ => binary_inj _ _ _) ?_ ?_ L hl
  · intro n w r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    cases w i <;> simp [symbol]
  · intro n w h
    have he := congrArg List.length h
    simp [binaryList,(hn n).ne'] at he
  · intros
    simp [binaryList]

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} [IsProbabilityMeasure μ]

/-- The exact-reading part of the resolution theorem, under the weaker
growth condition L²/N → 0 and just pairwise independence of the signs. -/
theorem exact_reading (P : Process μ ℱ B) (α : ℝ) (hα : 0 < α)
    (N : ℕ → ℕ) (hn : ∀ n, 0 < N n) (L : ℕ → ℝ) (hl : ∀ n, 0 < L n)
    (hr : Tendsto (fun n => (L n)^2/N n) atTop (𝓝 0))
    (ν : (n : ℕ) → ℝ → Measure (Word (N n))) [∀ n δ, IsProbabilityMeasure (ν n δ)]
    (hν : ∀ n δ, δ ∈ Icc (1:ℝ) 2 → ClockLaw (ν n δ) (L n) δ) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ c ∉ S,
      let Q := fun n δ => (ν n δ).map (single α hα (L n) c)
      Tendsto (fun n => deficiency P.curveLaw (Q n)) atTop (𝓝 1) ∧
      Tendsto (fun n => deficiency (Q n) P.curveLaw) atTop (𝓝 0) := by
  obtain ⟨S,hS,hs⟩ := generic_binary α hα N hn L hl
  refine ⟨S,hS,?_⟩
  intro c hc Q
  haveI hp (n : ℕ) (δ : ℝ) : IsProbabilityMeasure (Q n δ) :=
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  exact dichotomy P Q hr (Eventually.of_forall fun n =>
    decode (ν n) _ (hs c hc n) (hν n) (hl n) (hn n))

assert_kernel_only generic_binary
assert_kernel_only exact_reading
end TetraStereo.Engine.RingSaddle.Resolution

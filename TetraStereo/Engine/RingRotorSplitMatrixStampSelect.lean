import TetraStereo.Engine.RingRotorSplit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # A measurable sequence approaching a target from the right

A reader receives positions with time stamps, possibly out of order.
The times can depend on the trajectory. Each selection has a default
value if no observation falls in the indicated interval.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Stamp

variable {ι : Type}

abbrev Record (ι : Type) := ℕ → ℝ × (ι → ℝ)

def Near (t : ℝ) (y : Record ι) := ∀ ε > 0, ∃ i, 0 < (y i).1 - t ∧ (y i).1 - t < ε

def accepts (t : ℝ) (k n : ℕ) (y : Record ι) :=
  0 < (y n).1 - t ∧ (y n).1 - t < 1 / ((k:ℝ)+1)

def eligible (t : ℝ) (k n : ℕ) (y : Record ι) :=
  accepts t k n y ∨ ¬ ∃ m, accepts t k m y

theorem eligible_exists (t : ℝ) (k : ℕ) (y : Record ι) : ∃ n, eligible t k n y := by
  by_cases h : ∃ n, accepts t k n y
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,Or.inl hn⟩
  exact ⟨0,Or.inr h⟩

theorem eligible_meas (t : ℝ) (k n : ℕ) :
    MeasurableSet {y : Record ι | eligible t k n y} := by
  have h (m : ℕ) : MeasurableSet {y : Record ι | accepts t k m y} := by
    have hm : Measurable (fun y : Record ι => (y m).1 - t) :=
      (measurable_pi_apply m).fst.sub_const _
    exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hd : MeasurableSet {y : Record ι | ∃ m, accepts t k m y} := by
    rw [setOf_exists]
    exact MeasurableSet.iUnion h
  exact (h n).union hd.compl

open Classical in
def pick (t : ℝ) (k : ℕ) (y : Record ι) := y (Nat.find (eligible_exists t k y))

open Classical in
@[fun_prop] theorem pick_meas (t : ℝ) (k : ℕ) : Measurable (pick (ι := ι) t k) :=
  Measurable.find (f := fun n y => y n) (p := eligible t k)
    (fun n => measurable_pi_apply n) (eligible_meas t k) (eligible_exists t k)

variable {t : ℝ} {y : Record ι}

open Classical in
theorem Near.bounds (h : Near t y) (k : ℕ) :
    0 < (pick t k y).1 - t ∧ (pick t k y).1 - t < 1 / ((k:ℝ)+1) :=
  (Nat.find_spec (eligible_exists t k y)).resolve_right
    (not_not.mpr (h _ (by positivity)))

theorem Near.limit (h : Near t y) :
    Tendsto (fun k => (pick t k y).1 - t) atTop (𝓝[>] 0) := by
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (h.bounds k).1.le)
      (fun k => (h.bounds k).2.le), Eventually.of_forall fun k => (h.bounds k).1⟩

assert_kernel_only pick_meas
assert_kernel_only Near.limit
end TetraStereo.Engine.RingSaddle.Split.Stamp

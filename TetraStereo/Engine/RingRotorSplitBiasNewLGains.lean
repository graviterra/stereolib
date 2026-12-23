import TetraStereo.Engine.RingRotorSplitBiasNewLMaximum

/-! # Exact gains of the stopped symmetric walk in the independent restart representation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

def completionGain (j : ℕ) :=
  spread (record j) (fun s => forecast j s+unitTime j) / spread (record j) finish
def earlierGain (j : ℕ) := spread (record j) (forecast j) / spread (record j) earlier
def highGain (j : ℕ) := spread (oriented j) (predictHigh j) / spread (oriented j) high

theorem agrees (H : Table) (hi : 1 ≤ i) :
    completionGain i = H.completion i ∧ earlierGain i = H.earlier i ∧
      highGain i = H.maximum i := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := spread_table H hi
  rw [completionGain,earlierGain,highGain,h₁,h₂,h₃,h₄,high_spread H hi,high_pred_spread H hi]
  exact ⟨rfl,rfl,rfl⟩

theorem gains {m : ℕ} (hm : 2 ≤ m) :
    completionGain m = (3*(m:ℝ)-2)/(9*(m+2)) ∧
    earlierGain m = 5*((m:ℝ)+1)*(3*m-2)/(3*(m+2)*(7*m-9)) ∧
    highGain m = 5*(6*(m:ℝ)^3+10*(m:ℝ)^2+9*m+2)/(3*(m+2)*(2*m+1)*(8*m-3)) := by
  obtain ⟨h₁,h₂,h₃⟩ := agrees Table.canonical (by omega : 1 ≤ m)
  rw [h₁,h₂,h₃]
  exact Table.canonical.gains hm

theorem reversal {m : ℕ} (hm : 2 ≤ m) :
    earlierGain 5 = 5/7 ∧
    (m < 10 → earlierGain (m+1) < earlierGain m) ∧
    (10 ≤ m → earlierGain m < earlierGain (m+1)) := by
  rw [(agrees Table.canonical (by decide : 1 ≤ 5)).2.1,
    (agrees Table.canonical (by omega : 1 ≤ m+1)).2.1,
    (agrees Table.canonical (by omega : 1 ≤ m)).2.1]
  exact Table.canonical.earlier_turn hm

assert_kernel_only agrees
assert_kernel_only gains
assert_kernel_only reversal
end TetraStereo.Engine.RingSaddle.Lattice.Walk

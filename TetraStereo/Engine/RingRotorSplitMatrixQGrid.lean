import TetraStereo.Engine.RingRotorSplitMatrixAnchorTight
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integrable
import Mathlib.Probability.Independence.BoundedContinuousFunction

/-! # Rational Gaussian grids with eventually exact observation times -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Wiener
namespace Grid

/-- Times not yet present in a grid are padded by the origin. -/
def node (n : ℕ) (q : ℚ) :=
  if 0 ≤ q ∧ q.den ≤ n then q.num.toNat * (n.factorial / q.den) else 0

theorem at_node {n : ℕ} {q : ℚ} (hq : 0 ≤ q) (hn : q.den ≤ n) :
    (node n q : ℝ) / n.factorial = q := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hc : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hf : (q.den : ℝ) * (↑(n.factorial / q.den) : ℝ) = n.factorial := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_factorial q.den_pos hn)
  have hi : (q.num.toNat : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  rw [node,if_pos ⟨hq,hn⟩,Nat.cast_mul,hi,Rat.cast_def,
    div_eq_div_iff hc.ne' hd.ne',← hf]
  ring

theorem before {n : ℕ} {s q : ℚ} (hs : 0 ≤ s) (hn : s.den ≤ n) (hq : q ≤ s) :
    node n q ≤ node n s := by
  by_cases h : 0 ≤ q ∧ q.den ≤ n
  · have he : (node n q : ℝ) / n.factorial ≤ (node n s : ℝ) / n.factorial := by
      rw [at_node h.1 h.2,at_node hs hn]
      exact_mod_cast hq
    have hc : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    exact_mod_cast (div_le_div_iff_of_pos_right hc).mp he
  · simp [node,h]

theorem node_zero {q : ℚ} (hq : q ≤ 0) (n : ℕ) : node n q = 0 := by
  by_cases h : 0 ≤ q
  · obtain rfl := le_antisymm hq h
    simp [node]
  · simp [node,h]

abbrev white (n : ℕ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => gaussianReal 0 (1 / (n.factorial : ℝ)).toNNReal

def sample (n : ℕ) (x : ℕ → ℝ) (q : ℚ) := ∑ j ∈ Finset.range (node n q), x j

@[fun_prop] theorem sample_meas (n : ℕ) : Measurable (sample n) := by
  unfold sample
  fun_prop

def law (n : ℕ) : ProbabilityMeasure (ℚ → ℝ) :=
  ⟨(white n).map (sample n), Measure.isProbabilityMeasure_map (sample_meas n).aemeasurable⟩

theorem rows (n : ℕ) : iIndepFun (fun j (x : ℕ → ℝ) => x j) (white n) :=
  iIndepFun_infinitePi (P := fun _ => gaussianReal 0 (1 / (n.factorial : ℝ)).toNNReal)
    (X := fun _ (t : ℝ) => t) (fun _ => measurable_id)

assert_kernel_only at_node
assert_kernel_only before
assert_kernel_only node_zero
assert_kernel_only sample_meas
assert_kernel_only rows

end Grid
end TetraStereo.Engine.RingSaddle.Wiener

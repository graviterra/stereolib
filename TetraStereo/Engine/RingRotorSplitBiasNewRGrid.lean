import TetraStereo.Engine.RingRotorSplitBiasNewRBand

/-! # Dominating the maximum along a finite grid by squared variation -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.Uniform

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
  {l r B : ℝ}

open Mesh

def charge (X : ℝ → Ω → ℝ) (l r : ℝ) (n : ℕ) (ω : Ω) :=
  X l ω ^ 2 + ∑ i ∈ Finset.range (n+1),
    |X (node l r n (i+1)) ω ^ 2-X (node l r n i) ω ^ 2|

omit [MeasurableSpace Ω] in
theorem node_charge (X : ℝ → Ω → ℝ) (l r : ℝ) (n : ℕ) (ω : Ω) {j : ℕ} (hj : j ≤ n+1) :
    X (node l r n j) ω ^ 2 ≤ charge X l r n ω := by
  let f (i) := X (node l r n i) ω ^ 2
  have he : ∑ i ∈ Finset.range j, (f (i+1)-f i) = X (node l r n j) ω ^ 2 - X l ω ^ 2 := by
    rw [Finset.sum_range_sub]
    simp [f]
  rw [charge,add_comm,← sub_le_iff_le_add,← he]
  exact (Finset.sum_le_sum fun i _ => le_abs_self (f (i+1)-f i)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun _ _ _ => abs_nonneg _))

theorem Band.grid (h : Band μ X l r B) (hl : l < r) (n : ℕ) :
    Integrable (charge X l r n) μ ∧
      (∫ ω, charge X l r n ω ∂μ) ≤ B+4*√B*(r-l) := by
  let a := node l r n
  let f (i : ℕ) (ω : Ω) := |X (a (i+1)) ω ^ 2-X (a i) ω ^ 2|
  have hb (i : ℕ) (hi : i ≤ n+1) : a i ∈ Icc l r :=
    ⟨by simpa [a] using (Mesh.mono hl n).monotone (Nat.zero_le i),
      by simpa [a] using (Mesh.mono hl n).monotone hi⟩
  have hi (i : ℕ) (hi : i ∈ Finset.range (n+1)) : Integrable (f i) μ := by
    have he := Finset.mem_range.mp hi
    exact ((h.paid _ (hb (i+1) he)).sub (h.paid _ (hb i he.le))).abs
  have hm := h.paid _ (left_mem_Icc.mpr hl.le)
  have hs := integrable_finset_sum _ hi
  refine ⟨hm.add hs,?_⟩
  unfold charge
  erw [integral_add hm hs, integral_finset_sum _ hi]
  apply add_le_add (h.small _ (left_mem_Icc.mpr hl.le))
  have he : ∑ i ∈ Finset.range (n+1), (a (i+1) - a i) = r-l := by
    rw [Finset.sum_range_sub]
    simp [a]
  rw [← he, Finset.mul_sum]
  refine Finset.sum_le_sum fun i h' => ?_
  have hu := Finset.mem_range.mp h'
  exact h.budget (hb i hu.le) (hb (i+1) hu) (Mesh.mono hl n (Nat.lt_succ_self i))

assert_kernel_only node_charge
assert_kernel_only Band.grid
end TetraStereo.Engine.RingSaddle.Spectral.Uniform

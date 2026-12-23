import TetraStereo.Engine.RingRotorSplitMatrixQGrid

/-! # Exact laws for increments in the factorial grid -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Wiener
namespace Grid

theorem block_law (n : ℕ) (I : Finset ℕ) :
    (white n).map (fun x => ∑ j ∈ I, x j) =
      gaussianReal 0 ((I.card : ℝ) / n.factorial).toNNReal := by
  let X := fun j (x : ℕ → ℝ) => x j
  have hx (j : ℕ) : (white n).map (X j) =
      gaussianReal 0 (1 / (n.factorial : ℝ)).toNNReal :=
    Measure.infinitePi_map_eval _ _
  rw [show (fun (x : ℕ → ℝ) => ∑ j ∈ I, x j) = ∑ j ∈ I, X j by ext; simp [X]]
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_div,
      Real.toNNReal_zero, gaussianReal_zero_var]
    exact (Measure.map_const (white n) (0 : ℝ)).trans (by simp)
  | @insert i J h ih =>
    have hi : iIndepFun X (white n) := rows n
    have he := gaussianReal_add_gaussianReal_of_indepFun
      (hi.indepFun_finset_sum_of_notMem (fun j => measurable_pi_apply j) h).symm (hx i) ih
    rw [Finset.sum_insert h,Finset.card_insert_of_notMem h,he,zero_add,Nat.cast_add,
      Nat.cast_one,add_comm (J.card : ℝ),add_div,
      Real.toNNReal_add (by positivity) (by positivity)]

theorem difference {n : ℕ} {s t : ℚ} (hs : 0 ≤ s)
    (ht : s ≤ t) (hm : t.den ≤ n) (x : ℕ → ℝ) :
    sample n x t - sample n x s =
      ∑ j ∈ Finset.Ico (node n s) (node n t), x j := by
  have he := Finset.sum_range_add_sum_Ico x (before (hs.trans ht) hm ht)
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact he.symm)

theorem increment {n : ℕ} {s t : ℚ} (hs : 0 ≤ s) (hn : s.den ≤ n)
    (ht : s ≤ t) (hm : t.den ≤ n) :
    (law n : Measure (ℚ → ℝ)).map (fun x => x t - x s) =
      gaussianReal 0 ((t : ℝ) - s).toNNReal := by
  change ((white n).map (sample n)).map _ = _
  rw [Measure.map_map (by fun_prop) (sample_meas n)]
  simp only [Function.comp_def,difference hs ht hm]
  rw [block_law,Nat.card_Ico,Nat.cast_sub (before (hs.trans ht) hm ht),
    sub_div,at_node (hs.trans ht) hm,at_node hs hn]

theorem marginal (n : ℕ) (q : ℚ) :
    (law n : Measure (ℚ → ℝ)).map (Function.eval q) =
      gaussianReal 0 ((node n q : ℝ) / n.factorial).toNNReal := by
  change ((white n).map (sample n)).map _ = _
  rw [Measure.map_map (measurable_pi_apply q) (sample_meas n)]
  simpa only [Finset.card_range] using block_law n (Finset.range (node n q))

assert_kernel_only block_law
assert_kernel_only difference
assert_kernel_only increment
assert_kernel_only marginal

end Grid
end TetraStereo.Engine.RingSaddle.Wiener

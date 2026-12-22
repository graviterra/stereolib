import TetraStereo.Replication.SplitDense
import TetraStereo.Replication.SplitEnds
import TetraStereo.Replication.GraphOptimum

/-!
# The exact unrestricted delay of a clique with one heavier edge
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
universe u v
variable {I : Type u} [Fintype I]

/-- The larger edge can have arbitrarily large weight. Its excess adds
linearly even though the uniform part of the answer is exponential. -/
theorem heavy_edge_delay (G : Graph I) (a b : I) (q z : ℕ) (ne : a ≠ b) (pos : 0 < q)
    (up : G.q b a = q + z)
    (same : ∀ i j, i ≠ j → ¬(i = b ∧ j = a) → ¬(i = a ∧ j = b) → G.q i j = q) :
    ∃ f : I → ℕ, Cheapest G f ∧
      (∑ i, paths G f i) = (∑ k ∈ range (Fintype.card I), (q+1)^k) + z ∧
      Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
        (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → (∑ i, paths G f i) ≤ ∑ j, w j := by
  let H := constantGraph I q
  have rev : G.q a b = q+z := (G.symm a b).trans up
  have base (i j : I) (h : i ≠ j) : q ≤ G.q i j := by
    by_cases u : i = b ∧ j = a
    · obtain ⟨rfl,rfl⟩ := u; omega
    by_cases v : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := v; omega
    exact (same i j h u v).symm.le
  have two : 2*z ≤ ∑ i, ∑ j, (G.q i j - q) := by
    let S := fun i => ∑ j, (G.q i j - q)
    have one (i j) (e : G.q i j = q+z) : z ≤ S i := by
      have t := single_le_sum (s := univ) (f := fun k => G.q i k - q)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      simpa only [e,Nat.add_sub_cancel_left] using t
    have t := sum_le_sum_of_subset_of_nonneg (f := S) (subset_univ ({a,b} : Finset I))
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne] at t
    rw [two_mul]
    exact (Nat.add_le_add (one a b rev) (one b a up)).trans t
  have off (i j) (x : ¬(i = b ∧ j = a)) (y : ¬(i = a ∧ j = b)) :
      G.q i j = H.q i j := by
    by_cases ij : i = j
    · subst j; rw [G.diag,H.diag]
    exact (same i j ij x y).trans (constantGraph_edge q i j ij).symm
  obtain ⟨f,hf,cost⟩ := ends_order G H a b z ne
    (by rw [show H.q b a = q from constantGraph_edge q b a ne.symm,up]) off
  rw [uniform_sum H q (constantGraph_edge q) f hf] at cost
  refine ⟨f,⟨hf,?_⟩,cost,legal_gains (order_form G f hf),unit_totals G f,?_⟩
  · intro t ht
    have lower := delay_dense G q pos base _ (legal_gains (order_form G t ht))
      (paths G t) (fun i => (unit_totals G t i).symm ▸ one_pos)
    omega
  · intro J _ g hg w hw
    have lower := delay_dense G q pos base g hg w hw
    omega

#print axioms heavy_edge_delay
end Replication.GraphMargin

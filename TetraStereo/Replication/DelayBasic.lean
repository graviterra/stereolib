import TetraStereo.Replication.DelayBasicBins
import TetraStereo.Replication.GraphOptimum

/-!
# Arbitrary integer delays and bipartite exactness

The edge count is doubled so all formulas stay in the natural numbers.
For a bipartite support graph we attain this lower bound by putting every
vertex on one side first. The positive edge weights need not agree.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

universe u v
variable {I : Type u} [Fintype I]

/-- Every winning word costs at least the vertex count plus the sum of
edge weights, regardless of the number and gains of its probes. -/
theorem delay_edge_bound {J : Type v} [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    2 * Fintype.card I + ∑ i, ∑ k, G.q i k ≤ 2 * ∑ j, w j := by
  let W := Σ j, Fin (w j)
  let a := fun (i : I) (p : W) => g i p.1
  have win (i : I) : 0 < ∑ p, a i p := by
    simpa [a,W,Fintype.sum_sigma,mul_comm] using hw i
  have block (i k : I) (e : i ≠ k) (s : Finset W) (hs : s.card ≤ G.q i k + 1) :
      (∑ p ∈ s, a i p) ≤ 0 ∨ (∑ p ∈ s, a k p) ≤ 0 := by
    let v : J → ℕ := fun j => ∑ p ∈ s, if p.1 = j then 1 else 0
    have hv : (∑ j, v j) ≤ G.q i k + 1 := by
      unfold v
      rw [sum_comm]
      simpa using hs
    have ht (r : I) : ∑ j, g r j * (v j : ℝ) = ∑ p ∈ s, a r p := by
      simp only [v,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]
      rw [sum_comm]
      simp [a,mul_ite]
    simpa only [ht] using hg.block i k e v hv
  simpa only [W,Fintype.card_sigma,Fintype.card_fin] using slot_cost G.q G.diag a
    (fun i k p => hg.single i k p.1) win block

private theorem one_edge_count (G : Graph I) (f : I → ℕ) (hf : Function.Injective f) :
    2 * (∑ i, ∑ j, if f j < f i then G.q i j else 0) = ∑ i, ∑ j, G.q i j := by
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy (f j) (f i) with h|h|h
  · simp [h,not_lt.mpr h.le]
  · obtain rfl := hf h
    simp [G.diag]
  · simp [h,not_lt.mpr h.le,G.symm j i]

/-- An explicit two-level order attains the lower bound on bipartite graphs. -/
theorem bipartite_paths (G : Graph I) (b : I → Bool)
    (hb : ∀ i j, b i = b j → G.q i j = 0) :
    ∃ f : I → ℕ, Function.Injective f ∧
      2 * (∑ i, paths G f i) = 2 * Fintype.card I + ∑ i, ∑ j, G.q i j := by
  let e := Fintype.equivFin I
  let f := fun i => if b i then Fintype.card I + (e i).val else (e i).val
  have hf : Function.Injective f := by
    intro i j h
    apply e.injective
    apply Fin.ext
    have hi := (e i).isLt
    have hj := (e j).isLt
    unfold f at h
    split_ifs at h <;> omega
  have earlier {i j : I} (h : f j < f i) (hne : G.q i j ≠ 0) :
      b j = false ∧ b i = true := by
    have ne : b i ≠ b j := fun t => hne (hb i j t)
    have hi := (e i).isLt
    cases hu : b i <;> cases hv : b j <;> simp [hu,hv,f] at h ne ⊢
    omega
  have source (i : I) (hi : b i = false) : paths G f i = 1 := by
    rw [paths,add_eq_left]
    apply sum_eq_zero
    intro j _
    split
    · rename_i h
      have z : G.q i j = 0 := by
        by_contra hn
        have := (earlier h hn).2
        simp [hi] at this
      rw [z,zero_mul]
    · rfl
  have count (i : I) : paths G f i = 1 + ∑ j, if f j < f i then G.q i j else 0 := by
    rw [paths]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases h : f j < f i
    · by_cases hn : G.q i j = 0
      · simp [h,hn]
      · simp [h,source j (earlier h hn).1]
    · simp [h]
  refine ⟨f,hf,?_⟩
  simp only [count,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    Nat.mul_add,one_edge_count G f hf]

/-- A cheapest order on bipartite support is also optimal against arbitrary
integer words on arbitrary finite legal tables. The chosen word attains
one unit on every row. -/
theorem bipartite_delay (G : Graph I) (b : I → Bool)
    (hb : ∀ i j, b i = b j → G.q i j = 0) :
    ∃ f : I → ℕ, Cheapest G f ∧
      2 * (∑ i, paths G f i) = 2 * Fintype.card I + (∑ i, ∑ j, G.q i j) ∧
      Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
        ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
          (∑ i, paths G f i) ≤ ∑ j, w j := by
  obtain ⟨f,hf,hcount⟩ := bipartite_paths G b hb
  refine ⟨f,⟨hf,?_⟩,hcount,legal_gains (order_form G f hf),unit_totals G f,?_⟩
  · intro t ht
    have z := delay_edge_bound G _ (legal_gains (order_form G t ht)) (paths G t)
      (fun i => (unit_totals G t i).symm ▸ one_pos)
    omega
  · intro J _ g hg w hw
    have z := delay_edge_bound G g hg w hw
    omega

#print axioms delay_edge_bound
#print axioms bipartite_paths
#print axioms bipartite_delay
end Replication.GraphMargin

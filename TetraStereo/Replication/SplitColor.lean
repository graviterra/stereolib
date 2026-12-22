import TetraStereo.Replication.GraphEdges

/-!
# A two-coloring of the forward edges

Work down from the highest rank. Color a vertex true exactly when it
has a false successor. A monochromatic edge then has two true endpoints,
each with a false successor outside the edge.
-/
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I]

private theorem successor_color (R : I → I → Prop) (r : I → ℕ)
    (hr : ∀ i j, R i j → r i < r j) :
    ∃ b : I → Bool, ∀ i, b i = true ↔ ∃ j, R i j ∧ b j = false := by
  classical
  let M := univ.sup r
  have layers (n : ℕ) : ∃ b : I → Bool, ∀ i, M < r i + n →
      (b i = true ↔ ∃ j, R i j ∧ b j = false) := by
    induction n with
    | zero =>
      refine ⟨fun _ => false, fun i h => ?_⟩
      have : r i ≤ M := le_sup (f := r) (mem_univ i)
      omega
    | succ n ih =>
      obtain ⟨b,hb⟩ := ih
      let c := fun i => decide (∃ j, R i j ∧ b j = false)
      have rule (i : I) : c i = true ↔ ∃ j, R i j ∧ b j = false := by simp [c]
      have stable (i : I) (hi : M < r i + n) : c i = b i := by
        rw [Bool.eq_iff_iff, rule, hb i hi]
      refine ⟨c, fun i hi => ?_⟩
      rw [rule]
      refine exists_congr fun j => and_congr_right fun hij => ?_
      rw [stable j (by have := hr i j hij; omega)]
  obtain ⟨b,hb⟩ := layers (M+1)
  exact ⟨b, fun i => hb i (by omega)⟩

theorem branch_color (R : I → I → Prop) (r : I → ℕ) (hr : ∀ i j, R i j → r i < r j) :
    ∃ b : I → Bool, ∀ i j, R i j → b i = b j →
      (∃ k, k ≠ j ∧ R i k) ∧ (∃ k, k ≠ i ∧ R j k) := by
  obtain ⟨b,hb⟩ := successor_color R r hr
  refine ⟨b, fun i j hij he => ?_⟩
  have hj : b j = true := by
    cases e : b j with
    | false =>
      have hi := (hb i).mpr ⟨j,hij,e⟩
      simp [he,e] at hi
    | true => rfl
  have hi := he.trans hj
  obtain ⟨k,hik,hk⟩ := (hb i).mp hi
  obtain ⟨l,hjl,hl⟩ := (hb j).mp hj
  exact ⟨⟨k, by rintro rfl; simp [hk] at hj, hik⟩,
    ⟨l, by rintro rfl; simp [hl] at hi, hjl⟩⟩

#print axioms branch_color
end Replication.GraphMargin

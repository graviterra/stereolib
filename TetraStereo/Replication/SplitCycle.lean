import TetraStereo.Replication.GraphEdges

/-!
# Cutting an odd cycle at a prescribed vertex

An alternating coloring cannot close around the cycle. After removing
one vertex, clockwise distance from it colors the remaining path and
distinguishes its endpoints. Only the support of the weights matters.
-/
namespace Replication.GraphMargin

variable {n : ℕ} {G : Graph (Fin (2*n+3))}

/-- Consecutive labels and the closing edge carry positive weights. -/
def OddCycle (G : Graph (Fin (2*n+3))) : Prop :=
  ∀ i j, 0 < G.q i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 2*n+2 ∧ j.val = 0) ∨ (j.val = 2*n+2 ∧ i.val = 0)

theorem OddCycle.nonbipartite (h : OddCycle G) :
    ¬ ∃ b : Fin (2*n+3) → Bool, ∀ i j, b i = b j → G.q i j = 0 := by
  rintro ⟨b,hb⟩
  have flip (i j : Fin (2*n+3)) (e : i.val + 1 = j.val) : b i ≠ b j :=
    fun c => ((h i j).mpr (.inl e)).ne' (hb i j c)
  have twice : ∀ x y z : Bool, x ≠ y → y ≠ z → x = z := by decide
  have even (k : ℕ) (hk : k ≤ n+1) :
      b ⟨2*k,by omega⟩ = b ⟨0,by omega⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have a := flip ⟨2*k,by omega⟩ ⟨2*k+1,by omega⟩ rfl
      have c := flip ⟨2*k+1,by omega⟩ ⟨2*(k+1),by omega⟩ (by dsimp; omega)
      exact (twice _ _ _ a c).symm.trans (ih (by omega))
  have close := (h ⟨2*(n+1),by omega⟩ ⟨0,by omega⟩).mpr
    (.inr (.inr (.inl ⟨by dsimp; omega,rfl⟩)))
  exact close.ne' (hb _ _ (even (n+1) le_rfl))

/-- The successor and predecessor of the cut receive opposite colors. -/
theorem OddCycle.cut (h : OddCycle G) (m : Fin (2*n+3)) :
    ∃ (a b : Fin (2*n+3)) (c : Fin (2*n+3) → Bool),
      (∀ j, 0 < G.q m j ↔ j = a ∨ j = b) ∧
      (∀ i j, i ≠ m → j ≠ m → 0 < G.q i j → c i ≠ c j) ∧
      c a = false ∧ c b = true := by
  let a : Fin (2*n+3) := ⟨if m.val = 2*n+2 then 0 else m.val+1,by split <;> omega⟩
  let b : Fin (2*n+3) := ⟨if m.val = 0 then 2*n+2 else m.val-1,by split <;> omega⟩
  let d (i : Fin (2*n+3)) :=
    if m.val ≤ i.val then i.val - m.val else i.val + (2*n+3) - m.val
  have da : d a = 1 := by simp only [d,a]; split_ifs <;> omega
  have db : d b = 2*n+2 := by simp only [d,b]; split_ifs <;> omega
  refine ⟨a,b,fun i => decide (d i % 2 = 0),?_,?_,?_,?_⟩
  · intro j
    simp only [h m j, Fin.ext_iff, a, b]
    split_ifs <;> omega
  · intro i j hi hj hij
    have e := (h i j).mp hij
    have near : d i + 1 = d j ∨ d j + 1 = d i := by
      unfold d
      split_ifs <;> omega
    rw [ne_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    omega
  · simp [da]
  · rw [decide_eq_true_eq, db]
    omega

#print axioms OddCycle.nonbipartite
#print axioms OddCycle.cut
end Replication.GraphMargin

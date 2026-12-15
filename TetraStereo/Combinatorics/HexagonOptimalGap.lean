import TetraStereo.Combinatorics.HexagonStripTransfer
import TetraStereo.Combinatorics.HexagonRealizeEdges

/-!
# Optimal nonbonded clearance on the strip

The two ends of every rung lie at squared distance 8/3 and have no bond.
At adjacent rungs the two crossed rail diagonals have squared length 11/3.
It follows that the candidate 8/3 floor only needs checking on adjacent
middle sites and on pairs at least two rungs apart.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

variable {L : ℕ} {A X B : ℕ → V}

private theorem Bond.labels {u v : Site L} (e : Bond u v) :
    u.2 = 1 ∨ v.2 = 1 ∨ u.2 = v.2 := by
  induction e with
  | ax | bx => exact Or.inr (Or.inl rfl)
  | aa | bb => exact Or.inr (Or.inr rfl)
  | rev _ ih =>
    rcases ih with hu|hv|he
    · exact Or.inr (Or.inl hu)
    · exact Or.inl hv
    · exact Or.inr (Or.inr he.symm)

/-- A two-bond endpoint pair puts a sharp upper limit on every strip. -/
theorem Ideal.ceiling (h : Ideal L A X B) :
    ∃ i j : Site L, i ≠ j ∧ ¬ Bond i j ∧ ‖site A X B i - site A X B j‖^2 = 8/3 := by
  let o : Fin (L+1) := ⟨0, by omega⟩
  refine ⟨(o,0), (o,2), ?_, ?_, h.rung 0 (Nat.zero_le _)⟩
  · exact fun he => (by decide : (0:Fin 3) ≠ 2) (congrArg Prod.snd he)
  · intro e
    exact (by decide : ¬ ((0:Fin 3) = 1 ∨ (2:Fin 3) = 1 ∨ (0:Fin 3) = 2)) e.labels

/-- The two opposite-rail diagonals have the same squared length. -/
theorem Ideal.diagonals (h : Ideal L A X B) (hL : 2 ≤ L)
    (i : ℕ) (hi : i < L) :
    ‖A i - B (i+1)‖^2 = 11/3 ∧ ‖B i - A (i+1)‖^2 = 11/3 := by
  have hm : A i - B (i+1) = (A 0 - B 0) - step A i := by
    rw [← h.offset hL i hi.le, h.parallel hL i hi, step]
    module
  have hp : A (i+1) - B i = step A i + (A 0 - B 0) := by
    rw [← h.offset hL i hi.le, step, sub_add_sub_cancel]
  have ha : ‖step A i‖^2 = 1 := h.first.bond i hi
  constructor
  · rw [hm, norm_sub_rev, norm_sub_sq_real, ha, h.perp hL i hi, h.rung 0 (by omega)]
    norm_num
  · rw [norm_sub_rev, hp, norm_add_sq_real, ha, h.perp hL i hi, h.rung 0 (by omega)]
    norm_num

private theorem Ideal.on_rung (h : Ideal L A X B)
    (i : Fin (L+1)) (x y : Fin 3) (hne : (i,x) ≠ (i,y))
    (hn : ¬ Bond (L := L) (i,x) (i,y)) :
    ‖site A X B (L := L) (i,x) - site A X B (L := L) (i,y)‖^2 = 8/3 := by
  have hx : x ≠ y := fun he => hne (by rw [he])
  have ab := h.rung i.val (by omega)
  fin_cases x <;> fin_cases y
  · exact (hx rfl).elim
  · exact (hn (.ax i)).elim
  · exact ab
  · exact (hn (.rev (.ax i))).elim
  · exact (hx rfl).elim
  · exact (hn (.rev (.bx i))).elim
  · rw [norm_sub_rev]
    exact ab
  · exact (hn (.bx i)).elim
  · exact (hx rfl).elim

private theorem Ideal.on_neighbors (h : Ideal L A X B) (hL : 2 ≤ L)
    (hxx : ∀ i, i < L → 8/3 ≤ ‖X (i+1) - X i‖^2)
    (i j : Fin (L+1)) (x y : Fin 3) (hij : i.val+1 = j.val)
    (hn : ¬ Bond (L := L) (i,x) (j,y)) :
    8/3 ≤ ‖site A X B (L := L) (i,x) - site A X B (L := L) (j,y)‖^2 := by
  have hi : i.val < L := by omega
  obtain ⟨ab,ba⟩ := h.diagonals hL i.val hi
  have ax := h.first.left i.val hi
  have xa := h.first.right i.val hi
  have bx := h.second.left i.val hi
  have xb := h.second.right i.val hi
  have xx := hxx i.val hi
  rw [hij] at ax xa bx xb ab ba xx
  have lower : (8:ℝ)/3 ≤ 11/3 := by norm_num
  fin_cases x <;> fin_cases y
  · exact (hn (.aa i j hij)).elim
  · exact ax.ge
  · exact lower.trans ab.ge
  · rw [norm_sub_rev]
    exact xa.ge
  · rw [norm_sub_rev]
    exact xx
  · rw [norm_sub_rev]
    exact xb.ge
  · exact lower.trans ba.ge
  · exact bx.ge
  · exact (hn (.bb i j hij)).elim

/-- The assumed lower bounds suffice for the optimal 8/3 floor on
all nonbonded squared distances. -/
theorem Ideal.optimal_gaps (h : Ideal L A X B) (hL : 2 ≤ L)
    (hxx : ∀ i, i < L → 8/3 ≤ ‖X (i+1) - X i‖^2)
    (hgap : ∀ i j : Site L, i.1.val+2 ≤ j.1.val → 8/3 ≤ ‖site A X B j - site A X B i‖^2) :
    ∀ i j : Site L, i ≠ j → ¬ Bond i j → 8/3 ≤ ‖site A X B i - site A X B j‖^2 := by
  have ordered (u v : Site L) (hle : u.1.val ≤ v.1.val) (hne : u ≠ v) (hn : ¬ Bond u v) :
      8/3 ≤ ‖site A X B u - site A X B v‖^2 := by
    obtain ⟨i,x⟩ := u
    obtain ⟨j,y⟩ := v
    change i.val ≤ j.val at hle
    by_cases heq : i.val = j.val
    · obtain rfl := Fin.ext heq
      exact (h.on_rung i x y hne hn).ge
    by_cases hnext : i.val+1 = j.val
    · exact h.on_neighbors hL hxx i j x y hnext hn
    rw [norm_sub_rev]
    exact hgap (i,x) (j,y) (by change i.val+2 ≤ j.val; omega)
  intro i j hne hn
  rcases le_total i.1.val j.1.val with hle|hle
  · exact ordered i j hle hne hn
  rw [norm_sub_rev]
  exact ordered j i hle (Ne.symm hne) (fun g => hn g.rev)

assert_kernel_only Ideal.ceiling
assert_kernel_only Ideal.diagonals
assert_kernel_only Ideal.optimal_gaps

end TetraStereo.Combinatorics.HexagonStrip

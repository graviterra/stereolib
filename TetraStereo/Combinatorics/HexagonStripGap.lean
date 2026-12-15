import TetraStereo.Combinatorics.HexagonStripStrict

/-!
# Reducing strict spacing to a small set of scalar estimates

Within a rung, local geometry handles all distances. On adjacent rungs
the only distance still requiring a lower bound is the one between X sites.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

variable {L : ℕ} {A X B : ℕ → V}

private theorem gt_one {x : ℝ} (hx : 0 ≤ x) (h : 1 < x^2) : 1 < x := by
  nlinarith only [hx,h]

private theorem span_gt {p q : V} (h : ‖p-q‖^2 = 8/3) : 1 < ‖p-q‖ :=
  gt_one (norm_nonneg _) (by rw [h]; norm_num)

private theorem Ideal.cross_left (h : Ideal L A X B) (hL : 2 ≤ L)
    (i : ℕ) (hi : i < L) : 1 < ‖A i - B (i+1)‖ := by
  have hd : A i - B (i+1) = (A 0 - B 0) - step A i := by
    rw [← h.offset hL i hi.le, h.parallel hL i hi, step]
    module
  have ha : ‖step A i‖^2 = 1 := h.first.bond i hi
  apply gt_one (norm_nonneg _)
  rw [hd, norm_sub_rev, norm_sub_sq_real, ha, h.perp hL i hi, h.rung 0 (by omega)]
  norm_num

private theorem Ideal.cross_right (h : Ideal L A X B) (hL : 2 ≤ L)
    (i : ℕ) (hi : i < L) : 1 < ‖B i - A (i+1)‖ := by
  have hd : A (i+1) - B i = step A i + (A 0 - B 0) := by
    rw [← h.offset hL i hi.le, step, sub_add_sub_cancel]
  have ha : ‖step A i‖^2 = 1 := h.first.bond i hi
  apply gt_one (norm_nonneg _)
  rw [norm_sub_rev, hd, norm_add_sq_real, ha, h.perp hL i hi, h.rung 0 (by omega)]
  norm_num

private theorem Ideal.same (h : Ideal L A X B)
    (i : Fin (L+1)) (x y : Fin 3) (hne : (i,x) ≠ (i,y))
    (hn : ¬ Bond (L := L) (i,x) (i,y)) :
    1 < ‖site A X B (L := L) (i,x) - site A X B (L := L) (i,y)‖ := by
  have ab := span_gt (h.rung i.val (by omega))
  fin_cases x <;> fin_cases y
  · exact (hne rfl).elim
  · exact (hn (.ax i)).elim
  · exact ab
  · exact (hn (.rev (.ax i))).elim
  · exact (hne rfl).elim
  · exact (hn (.rev (.bx i))).elim
  · change 1 < ‖B i.val - A i.val‖
    rw [norm_sub_rev]
    exact ab
  · exact (hn (.bx i)).elim
  · exact (hne rfl).elim

private theorem Ideal.neighbor (h : Ideal L A X B) (hL : 2 ≤ L)
    (hxx : ∀ i, i < L → 1 < ‖X (i+1) - X i‖)
    (i j : Fin (L+1)) (x y : Fin 3) (hij : i.val+1 = j.val)
    (hn : ¬ Bond (L := L) (i,x) (j,y)) :
    1 < ‖site A X B (L := L) (i,x) - site A X B (L := L) (j,y)‖ := by
  have hi : i.val < L := by omega
  fin_cases x <;> fin_cases y
  · exact (hn (.aa i j hij)).elim
  · change 1 < ‖A i.val - X j.val‖
    rw [← hij]
    exact span_gt (h.first.left i.val hi)
  · change 1 < ‖A i.val - B j.val‖
    rw [← hij]
    exact h.cross_left hL i.val hi
  · change 1 < ‖X i.val - A j.val‖
    rw [← hij, norm_sub_rev]
    exact span_gt (h.first.right i.val hi)
  · change 1 < ‖X i.val - X j.val‖
    rw [← hij, norm_sub_rev]
    exact hxx i.val hi
  · change 1 < ‖X i.val - B j.val‖
    rw [← hij, norm_sub_rev]
    exact span_gt (h.second.right i.val hi)
  · change 1 < ‖B i.val - A j.val‖
    rw [← hij]
    exact h.cross_right hL i.val hi
  · change 1 < ‖B i.val - X j.val‖
    rw [← hij]
    exact span_gt (h.second.left i.val hi)
  · exact (hn (.bb i j hij)).elim

theorem Ideal.separated_of_strict (h : Ideal L A X B) (hs : Strict L A X B) :
    Separated L A X B := by
  have bound {i j : Site L} (hne : i ≠ j) : 1 ≤ ‖site A X B i - site A X B j‖ := by
    by_cases e : Bond i j
    · nlinarith only [h.length e, norm_nonneg (site A X B i - site A X B j)]
    · exact (hs i j hne e).le
  intro i j hij hj p q hp hq
  let u : Fin (L+1) := ⟨i, by omega⟩
  let v : Fin (L+1) := ⟨j, by omega⟩
  have atSite (a : Fin (L+1)) (x : V)
      (hx : x = A a.val ∨ x = B a.val ∨ x = X a.val) :
      ∃ y, x = site (L := L) A X B (a,y) := by
    rcases hx with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨x,rfl⟩ := atSite u p hp
  obtain ⟨y,rfl⟩ := atSite v q hq
  exact bound (fun e => hij.ne (congrArg (fun t : Site L => t.1.val) e))

theorem Ideal.of_gaps (h : Ideal L A X B) (hL : 2 ≤ L)
    (hxx : ∀ i, i < L → 1 < ‖X (i+1) - X i‖)
    (hgap : ∀ i j : Site L, i.1.val+2 ≤ j.1.val → 1 < ‖site A X B j - site A X B i‖) :
    Strict L A X B ∧ Embedded L A X B := by
  have ordered (u v : Site L) (hle : u.1.val ≤ v.1.val) (hne : u ≠ v) (hn : ¬ Bond u v) :
      1 < ‖site A X B u - site A X B v‖ := by
    obtain ⟨i,x⟩ := u
    obtain ⟨j,y⟩ := v
    change i.val ≤ j.val at hle
    by_cases heq : i.val = j.val
    · obtain rfl := Fin.ext heq
      exact h.same i x y hne hn
    by_cases hnext : i.val+1 = j.val
    · exact h.neighbor hL hxx i j x y hnext hn
    rw [norm_sub_rev]
    exact hgap (i,x) (j,y) (by change i.val+2 ≤ j.val; omega)
  have hs : Strict L A X B := by
    intro u v hne hn
    rcases le_total u.1.val v.1.val with hle|hle
    · exact ordered u v hle hne hn
    rw [norm_sub_rev]
    exact ordered v u hle (Ne.symm hne) (fun g => hn g.rev)
  exact ⟨hs, h.embedding (h.separated_of_strict hs)⟩

assert_kernel_only Ideal.separated_of_strict
assert_kernel_only Ideal.of_gaps

end TetraStereo.Combinatorics.HexagonStrip

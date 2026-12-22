import TetraStereo.Replication.GraphRation

/-!
# Residual allowances in a strictly winning integer word

The losses in a row are integers except possibly for one two-way edge.
After clearing its denominator, the strict residual is a positive integer.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] {G : Graph I} {L : I → I → ℝ}

/-- Strict positivity alone implies that two-way edges form a matching. -/
theorem strict_matching {x : I → ℝ} (h : Form G L) (hx : 0 ≤ x)
    (hw : ∀ i, (∑ j, L i j * x j) < x i) {i j k : I}
    (hj : Mixed L i j) (hk : Mixed L i k) : j = k := by
  classical
  have large (u : I) (hu : Mixed L i u) : x i < 2 * (L i u * x u) := by
    have a : L u i * x i < x u :=
      (single_le_sum (f := fun v => L u v * x v)
        (fun v _ => mul_nonneg (h.2 u v).cell.nn (hx v)) (mem_univ i)).trans_lt (hw u)
    have b := (h.2 i u).cell.half hu.1 hu.2
    linarith [mul_le_mul_of_nonneg_right b (hx i),mul_lt_mul_of_pos_left a hu.1]
  by_contra bad
  have z := sum_le_sum_of_subset_of_nonneg (f := fun r => L i r * x r)
    (subset_univ ({j,k} : Finset I)) (fun r _ _ => mul_nonneg (h.2 i r).cell.nn (hx r))
  rw [sum_pair bad] at z
  linarith [large j hj,large k hk,hw i]

/-- Only the two-way entries need an explicit denominator certificate. -/
private theorem clear_row (h : Form G L) (n : I → ℕ) (i : I)
    (hi : (∑ j, L i j * (n j:ℝ)) < n i)
    {a : ℕ} (ha : 0 < a) (hd : ∀ j, Mixed L i j → ∃ b : ℕ, L i j * a = b) :
    1 ≤ ((n i:ℝ) - ∑ j, L i j * (n j:ℝ)) * a := by
  have den (j : I) : ∃ b : ℕ, L i j * a = b := by
    by_cases m : Mixed L i j
    · exact hd j m
    rcases (h.2 i j).cell.nn.eq_or_lt with e|e
    · exact ⟨0,by rw [← e,zero_mul,Nat.cast_zero]⟩
    have z : L j i = 0 :=
      le_antisymm (le_of_not_gt fun w => m ⟨e,w⟩) (h.2 j i).cell.nn
    obtain ⟨b,hb⟩ := Cell.whole (z ▸ (h.2 i j).cell)
    exact ⟨b*a,by rw [hb,Nat.cast_mul]⟩
  choose b hb using den
  have eq : (∑ j, L i j * (n j:ℝ)) * a = ((∑ j, b j * n j : ℕ) : ℝ) := by
    rw [sum_mul,Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_right_comm,hb,Nat.cast_mul]
  have lt := mul_lt_mul_of_pos_right hi (show 0 < (a:ℝ) by exact_mod_cast ha)
  rw [eq] at lt
  have int : (∑ j, b j * n j) < n i * a := by exact_mod_cast lt
  have one : ((∑ j, b j * n j : ℕ) : ℝ) + 1 ≤ (n i:ℝ) * a := by
    exact_mod_cast Nat.succ_le_of_lt int
  rw [sub_mul,eq]
  linarith

/-- Exact residuals seed every mixed allowance and each isolated row. -/
theorem seed (n : I → ℕ) (h : Form G L)
    (hw : ∀ i, (∑ j, L i j * (n j:ℝ)) < n i) :
    ∃ d : I → ℝ, (∀ i, 0 < d i) ∧
      (∀ i j, Mixed L i j → Ration (G.q i j) (L i j) (L j i) (d i) (d j)) ∧
      (∀ i, (∀ j, ¬ Mixed L i j) → 1 ≤ d i) ∧
      ∀ i, d i + ∑ j, L i j * (n j:ℝ) ≤ n i := by
  let d := fun i => (n i:ℝ) - ∑ j, L i j * (n j:ℝ)
  have same {i j k} (hj : Mixed L i j) (hk : Mixed L i k) : j = k :=
    strict_matching (x := fun i => (n i:ℝ)) h (fun _ => Nat.cast_nonneg _) hw hj hk
  refine ⟨d,fun i => sub_pos.mpr (hw i),?_,?_,fun i => (sub_add_cancel _ _).le⟩
  · intro i j m
    obtain ⟨s,hl,hk⟩ := h.2 i j
    refine ⟨s,hl,hk,clear_row h n i (hw i) s.ha ?_,clear_row h n j (hw j) s.hd ?_⟩
    · intro k mk
      rw [same mk m]
      exact ⟨s.b,hl⟩
    intro k mk
    rw [same mk (show Mixed L j i from ⟨m.2,m.1⟩)]
    exact ⟨s.c,hk⟩
  intro i no
  simpa [d] using clear_row h n i (hw i) (a := 1) one_pos (fun j hj => (no j hj).elim)

#print axioms strict_matching
#print axioms seed
end Replication.GraphMargin

import TetraStereo.Replication.GraphEdges

/-!
# Splitting a two-way edge

Each mixed block dominates a weighted average of its two pure orientations.
The weights depend only on the cell, even for unequal vertex inputs.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

private theorem price_one {D p r l k x y Q : ℝ}
    (hl : 0 < l) (hk : 0 < k) (hy : 0 ≤ y) (hx : l*y ≤ x)
    (hD : 0 < D) (he : D - D*l*k = 1) (hp : p = D*l) (hp' : 1 ≤ p)
    (hQ : 0 ≤ Q) (hq : Q ≤ p+r) :
    y - k*x ≤ x ∧ p*Q*(y-k*x) ≤ (p+r)*l*y := by
  have b : D*(y-k*x) ≤ y := by
    have a := mul_le_mul_of_nonneg_left hx (mul_pos hD hk).le
    have z : (D-D*l*k)*y = 1*y := by rw [he]
    linarith
  constructor
  · apply le_of_mul_le_mul_left _ hD
    calc
      _ ≤ y := b
      _ ≤ p*y := le_mul_of_one_le_left hy hp'
      _ = D*(l*y) := by rw [hp, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hD.le
  · calc
      _ = Q*l*(D*(y-k*x)) := by rw [hp]; ring
      _ ≤ Q*l*y := mul_le_mul_of_nonneg_left b (mul_nonneg hQ hl.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hl.le) hy

theorem prices {a : ℕ} {l k x y : ℝ} (h : Pattern a l k) (hl : 0 < l) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : l*y ≤ x) (h₂ : k*x ≤ y) :
    ∃ p r : ℝ, 0 < p ∧ 0 < r ∧
      (y-k*x ≤ x ∧ p*a*(y-k*x) ≤ (p+r)*l*y) ∧
      (x-l*y ≤ y ∧ r*a*(x-l*y) ≤ (r+p)*k*x) := by
  obtain ⟨s,el,ek⟩ := h
  have ha := s.ha
  have hd := s.hd
  have hb : 0 < s.b := by
    have w : 0 < (s.b:ℝ) := by rw [← el]; positivity
    exact_mod_cast w
  have hc : 0 < s.c := by
    have w : 0 < (s.c:ℝ) := by rw [← ek]; positivity
    exact_mod_cast w
  let D : ℝ := s.a*s.d
  let p : ℝ := s.b*s.d
  let r : ℝ := s.c*s.a
  have hp : 1 ≤ p := by unfold p; exact_mod_cast (show 1 ≤ s.b*s.d from Nat.mul_pos hb hd)
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ s.c*s.a from Nat.mul_pos hc ha)
  have ep : p = D*l := by unfold p D; rw [← el]; ring
  have er : r = D*k := by unfold r D; rw [← ek]; ring
  have det : (s.a:ℝ)*s.d = (s.b:ℝ)*s.c + 1 := by exact_mod_cast s.det
  have he : D-D*l*k = 1 := by
    rw [← el, ← ek] at det
    unfold D
    linarith
  have q : a ≤ s.b*s.d + s.c*s.a := by
    have outside := s.outside
    simp only [budget, one_mul] at outside
    have bd : s.b + s.d ≤ s.b*s.d + 1 := by nlinarith
    have ca : s.c + s.a ≤ s.c*s.a + 1 := by nlinarith
    omega
  have hq : (a:ℝ) ≤ p+r := by unfold p r; exact_mod_cast q
  have hD : 0 < D := by unfold D; positivity
  refine ⟨p,r,zero_lt_one.trans_le hp,zero_lt_one.trans_le hr,?_,?_⟩
  · exact price_one hl hk hy h₁ hD he ep hp (Nat.cast_nonneg _) hq
  · exact price_one hk hl hx h₂ hD (by linarith) er hr (Nat.cast_nonneg _) (by linarith)

variable {I : Type*} [Fintype I] {L : I → I → ℝ} {G : Graph I} {x : I → ℝ}

lemma row_strict (h : Form G L) (hx : 0 ≤ x) (he : step L x = x)
    (i j : I) : L i j * x j < x i := by
  have z := single_le_sum (s := univ) (f := fun r => L i r * x r)
    (fun r _ => mul_nonneg (h.2 i r).cell.nn (hx r)) (mem_univ j)
  linarith [show 1 + ∑ r, L i r * x r = x i from congrFun he i]

omit [Fintype I] in
lemma at_least_one (h : Form G L) {i j : I} (hl : 0 < L i j) (hn : ¬ Mixed L i j) :
    1 ≤ L i j := by
  have z : L j i = 0 := le_antisymm (le_of_not_gt fun w => hn ⟨hl,w⟩) (h.2 j i).cell.nn
  obtain ⟨n,e⟩ := Cell.whole (z ▸ (h.2 i j).cell)
  rw [e] at hl ⊢
  have hn : 0 < n := by exact_mod_cast hl
  exact_mod_cast (show 1 ≤ n from hn)

#print axioms prices
#print axioms row_strict
end Replication.GraphMargin

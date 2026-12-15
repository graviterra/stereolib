import TetraStereo.Combinatorics.HexagonTolerance
import TetraStereo.Combinatorics.HexagonRealizeEdges

/-!
# Perturbations specified directly on the bonds of the strip

The graph uses every edge of each rung and both rails. At each vertex we
bound the squared length error on every incident edge and the scalar
product error of every pair of distinct outgoing edge vectors. No errors
on nonlocal distances, normals or torsions are assumed.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

open scoped InnerProductSpace

structure Perturbed (L : ℕ) (A X B : ℕ → V) (δ : ℝ) : Prop where
  bond : ∀ {a b : Site L}, Bond a b →
    |‖site A X B a - site A X B b‖^2 - 1| ≤ δ^2
  angle : ∀ {a b c : Site L}, Bond a b → Bond a c → b ≠ c →
    |⟪site A X B b - site A X B a, site A X B c - site A X B a⟫_ℝ + 1/3| ≤ δ^2

variable {L : ℕ} {A X B : ℕ → V} {δ : ℝ}

private theorem Perturbed.local_near (h : Perturbed L A X B δ)
    {l a r x : Site L} (hl : Bond a l) (hr : Bond a r) (hx : Bond a x)
    (hlr : l ≠ r) (hlx : l ≠ x) (hrx : r ≠ x) :
    Near (site A X B a - site A X B l) (site A X B r - site A X B a)
      (site A X B a - site A X B x) δ := by
  refine ⟨h.bond hl, h.bond hr.rev, h.bond hx, ?_, ?_, ?_⟩
  · have u := h.angle hl hr hlr
    rw [← neg_sub (site A X B a) (site A X B l), inner_neg_left] at u
    rw [abs_le] at u ⊢
    constructor <;> linarith only [u.1,u.2]
  · have u := h.angle hl hx hlx
    rw [← neg_sub (site A X B a) (site A X B l),
        ← neg_sub (site A X B a) (site A X B x),
        inner_neg_left, inner_neg_right, neg_neg] at u
    exact u
  · have u := h.angle hr hx hrx
    rw [← neg_sub (site A X B a) (site A X B x), inner_neg_right] at u
    rw [abs_le] at u ⊢
    constructor <;> linarith only [u.1,u.2]

private theorem Perturbed.span (h : Perturbed L A X B δ)
    {a b c : Site L} (hb : Bond a b) (hc : Bond a c) (hne : b ≠ c) :
    |‖site A X B b - site A X B c‖^2 - 8/3| ≤ 4*δ^2 := by
  obtain ⟨l,r⟩ := abs_le.mp (h.angle hb hc hne)
  obtain ⟨x,y⟩ := abs_le.mp (h.bond hb.rev)
  obtain ⟨z,w⟩ := abs_le.mp (h.bond hc.rev)
  rw [← sub_sub_sub_cancel_right (site A X B b) (site A X B c) (site A X B a),
      norm_sub_sq_real, abs_le]
  constructor <;> linarith only [l,r,x,y,z,w]

theorem Perturbed.approx (h : Perturbed L A X B δ) : Approx L A X B δ := by
  constructor
  · intro i hi
    let u : Fin (L+1) := ⟨i,by omega⟩
    let v : Fin (L+1) := ⟨i+1,by omega⟩
    let w : Fin (L+1) := ⟨i+2,by omega⟩
    have hne : u ≠ w := by simp [u,w]
    simpa [site, step, u, v, w] using
      h.local_near (Bond.aa u v rfl).rev (Bond.aa v w rfl) (Bond.ax v)
        (by simp [hne]) (by simp) (by simp)
  · intro i hi
    let u : Fin (L+1) := ⟨i,by omega⟩
    let v : Fin (L+1) := ⟨i+1,by omega⟩
    let w : Fin (L+1) := ⟨i+2,by omega⟩
    have hne : u ≠ w := by simp [u,w]
    simpa [site, step, u, v, w] using
      h.local_near (Bond.bb u v rfl).rev (Bond.bb v w rfl) (Bond.bx v)
        (by simp [hne]) (by simp) (by simp)
  · intro i hi
    let u : Fin (L+1) := ⟨i,by omega⟩
    simpa [site,u] using h.span (Bond.ax u).rev (Bond.bx u).rev (by simp)

/-- A neighboring pair either stays in its rung with one middle site,
or takes one rail step with the same outer label. -/
private theorem Bond.shape {a b : Site L} (e : Bond a b) :
    (a.1.val = b.1.val ∧
      ((a.2.val = 1 ∧ b.2.val ≠ 1) ∨ (a.2.val ≠ 1 ∧ b.2.val = 1))) ∨
    (a.2.val = b.2.val ∧ a.2.val ≠ 1 ∧
      (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val)) := by
  induction e with
  | ax _ | bx _ => left; exact ⟨rfl, Or.inr ⟨by norm_num, rfl⟩⟩
  | aa _ _ h | bb _ _ h => right; exact ⟨rfl, by norm_num, Or.inl h⟩
  | rev _ ih => omega

private theorem Ideal.ordered_span (h : Ideal L A X B)
    {a b c : Site L} (hb : Bond a b) (hc : Bond a c) (hne : b ≠ c)
    (hle : b.1.val ≤ c.1.val) :
    ‖site A X B b - site A X B c‖^2 = 8/3 := by
  have u := hb.shape
  have v := hc.shape
  obtain ⟨i,x⟩ := b
  obtain ⟨j,y⟩ := c
  have dif : i.val ≠ j.val ∨ x.val ≠ y.val := by
    by_contra! q
    exact hne (Prod.ext (Fin.ext q.1) (Fin.ext q.2))
  dsimp only at u v hle
  by_cases he : i.val = j.val
  · have e : x = 0 ∧ y = 2 ∨ x = 2 ∧ y = 0 := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [site, he] using h.rung j.val (by omega)
    · rw [norm_sub_rev]
      simpa [site, he] using h.rung j.val (by omega)
  by_cases h1 : i.val+1 = j.val
  · have hi : i.val < L := by omega
    have e : x = 0 ∧ y = 1 ∨ x = 2 ∧ y = 1 ∨ x = 1 ∧ y = 0 ∨ x = 1 ∧ y = 2 := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [site, h1] using h.first.left i.val hi
    · simpa [site, h1] using h.second.left i.val hi
    · rw [norm_sub_rev]
      simpa [site, h1] using h.first.right i.val hi
    · rw [norm_sub_rev]
      simpa [site, h1] using h.second.right i.val hi
  have h2 : i.val+2 = j.val := by omega
  have hi : i.val+2 ≤ L := by omega
  have e : x = 0 ∧ y = 0 ∨ x = 2 ∧ y = 2 := by omega
  rw [norm_sub_rev]
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [site, h2] using h.first.span i.val hi
  · simpa [site, h2] using h.second.span i.val hi

/-- The original local distance constraints test every pair of edges
at a common vertex, including the two end rungs. -/
theorem Ideal.two_step (h : Ideal L A X B)
    {a b c : Site L} (hb : Bond a b) (hc : Bond a c) (hne : b ≠ c) :
    ‖site A X B b - site A X B c‖^2 = 8/3 := by
  rcases le_total b.1.val c.1.val with hl|hl
  · exact h.ordered_span hb hc hne hl
  · rw [norm_sub_rev]
    exact h.ordered_span hc hb hne.symm hl

theorem Ideal.perturbed (h : Ideal L A X B) (δ : ℝ) : Perturbed L A X B δ := by
  constructor
  · intro a b e
    rw [h.length e, sub_self, abs_zero]
    exact sq_nonneg _
  · intro a b c hb hc hne
    have hsq := h.two_step hb hc hne
    rw [← sub_sub_sub_cancel_right (site A X B b) (site A X B c) (site A X B a),
      norm_sub_sq_real, h.length hb.rev, h.length hc.rev] at hsq
    rw [abs_le]
    constructor <;> linarith only [hsq,sq_nonneg δ]

assert_kernel_only Perturbed.approx
assert_kernel_only Ideal.two_step
assert_kernel_only Ideal.perturbed

end

end TetraStereo.Combinatorics.HexagonStrip

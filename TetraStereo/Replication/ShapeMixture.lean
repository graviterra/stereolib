import TetraStereo.Replication.ShapeAllowance
import TetraStereo.Replication.FiberDual

/-!
# Exactly which pairs of simultaneous allowances work

The support bound holds in every direction, so one distribution can be
used for both probes. Conversely, two explicit tables force both inequalities.
-/

noncomputable section
namespace Replication.Shape

open Fiber

variable {t : Budget} {I : Type*} [Fintype I] [Nonempty I] {α β : ℝ}

/-- The same rival weights must meet both allowances. -/
def Joint (f g : I → ℝ) (α β : ℝ) : Prop :=
  ∃ p ∈ stdSimplex ℝ I, (∑ i, p i * f i) ≤ α ∧ (∑ i, p i * g i) ≤ β

theorem joint {f g : I → ℝ} (blocked : Blocked t f g) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (h : Adequate t α β) : Joint f g α β := by
  let F : I → Bool → ℝ := fun i j => if j then -g i else -f i
  let z : Bool → ℝ := fun j => if j then -β else -α
  suffices ∃ p ∈ stdSimplex ℝ I, z ≤ mean F p by
    obtain ⟨p, hp, he⟩ := this
    refine ⟨p, hp, ?_, ?_⟩
    · simpa [z, F, mean, Finset.sum_neg_distrib] using he false
    · simpa [z, F, mean, Finset.sum_neg_distrib] using he true
  apply (support_iff F z).mpr
  intro c hc
  have hx : 0 ≤ c false := hc false
  have hy : 0 ≤ c true := hc true
  obtain ⟨s, hs⟩ := cover t hx hy
  obtain ⟨i, hi⟩ := s.upper hx hy hs blocked
  apply le_trans _ (value_le _ _ i)
  have hw := hi.trans (s.allowance ha hb h hx hy)
  simp [value, F, z]
  linarith

private theorem needed (s : Cell t) (h : Joint s.first s.second α β) :
    1 ≤ s.X * α + s.Y * β := by
  obtain ⟨p,hp,ha,hb⟩ := h
  have both (i) : s.X * s.first i + s.Y * s.second i = 1 := by
    cases i
    · simp only [Cell.first, Cell.second, Bool.false_eq_true, if_false, mul_one]
      rw [← s.apex.1, Cell.rising]
      ring
    · simp only [Cell.first, Cell.second, if_true, mul_one]
      rw [← s.apex.2, Cell.falling]
      ring
  have he : (s.X : ℝ) * (∑ i, p i * s.first i) + (s.Y : ℝ) * (∑ i, p i * s.second i) = 1 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [mul_left_comm (s.X : ℝ) (p _) _, mul_left_comm (s.Y : ℝ) (p _) _,
      ← mul_add, both, mul_one]
    exact hp.2
  exact he.symm.le.trans (add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))

/-- Two explicit pairs of rivals already force both conditions. -/
theorem criterion (ha : 0 ≤ α) (hb : 0 ≤ β) :
    Adequate t α β ↔
    ∀ f g : Bool → ℝ, Blocked t f g → (∀ i, max (f i) 0 + max (g i) 0 = 1) →
      Joint f g α β := by
  constructor
  · exact fun h _ _ he _ => joint he ha hb h
  intro h
  have bound (s : Cell t) := needed s (h _ _ s.realizes s.summed)
  constructor
  · simpa [Cell.X, Cell.Y, Budget.atU, Budget.M, Nat.add_comm] using bound t.atU
  · simpa [Cell.X, Cell.Y, Budget.atV, Budget.L, Nat.add_comm] using bound t.atV

/-- The common allowance per unit cost is exactly the reciprocal
of the least unaffordable cost with a unit coordinate. -/
theorem scalar (t : Budget) {ε : ℝ} (he : 0 ≤ ε) :
    Adequate t (t.u * ε) (t.v * ε) ↔ 1 / (t.threshold : ℝ) ≤ ε := by
  have ht : (0 : ℝ) < t.threshold := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt t.bounds.1)
  rw [div_le_iff₀ ht]
  have u : ε * (t.fromU : ℝ) = t.u * ε + t.M * (t.v * ε) := by
    simp only [Budget.fromU, Budget.M, Nat.cast_mul, Nat.cast_add]
    ring
  have v : ε * (t.fromV : ℝ) = t.L * (t.u * ε) + t.v * ε := by
    simp only [Budget.fromV, Budget.L, Nat.cast_mul, Nat.cast_add]
    ring
  rw [Adequate, ← u, ← v, Budget.threshold, Nat.cast_min, mul_min_of_nonneg _ _ he, le_min_iff]

theorem price_example :
    let t : Budget := ⟨3, 5, 15, by decide, by decide, by decide, by decide⟩
    t.threshold = 17 ∧ t.u * 2 + t.v * 2 = t.n + 1 := by
  decide

#print axioms scalar
#print axioms price_example
#print axioms joint
#print axioms criterion
end Replication.Shape

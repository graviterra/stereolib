import TetraStereo.Combinatorics.FourLawWSharper

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

variable {s r : ℕ} {F : Fin s → Scalar n} {G : Fin r → Scalar n}

theorem strict_gap {u v d : ℝ} (pos : 0 < d)
    (le : ∀ a : ℝ, 2*a*d ≤ u + a^2*v) :
    0 < u ∧ 0 < v ∧ d^2 ≤ u*v := by
  have pv : 0 < v := by
    by_contra! no
    let a := (u+1)/(2*d)
    have e : 2*a*d = u+1 := by unfold a;field_simp
    linarith only [e,le a,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) no]
  have prod : d^2 ≤ u*v := by
    have t := le (d/v)
    field_simp at t
    nlinarith
  exact ⟨pos_of_mul_pos_left ((sq_pos_of_pos pos).trans_le prod) pv.le,pv,prod⟩

theorem uncertainty_product (bad : ¬ Wins x)
    (o : ∀ i, Order raw 1 (F i)) (h : Ortho x F) (hs : 0 < s)
    (q : ∀ i, Order raw 2 (G i)) (e : Ortho x G)
    (rep : ∀ b ∈ blocks x, ∀ f, Order raw 2 f → dot x (kernel G b) f = f b) :
    (r : ℝ) < uncertainty x G ∧ (s : ℝ) < uncertainty x F ∧
    (s:ℝ)^2 ≤ (uncertainty x G - r) * (uncertainty x F - s) := by
  let K : Projector x := ⟨kernel G,kernel_cost q,rep⟩
  have val : ∑ b ∈ blocks x, scoreAt x b (K.P b) = (r:ℝ) - uncertainty x G := score e
  have le (a : ℝ) : 2*a*s ≤ (uncertainty x G - r) + a^2*(uncertainty x F - s) := by
    have m := tradeoff bad K o h a
    rw [val] at m
    linarith
  obtain ⟨l,m,n0⟩ := strict_gap (by exact_mod_cast hs) le
  exact ⟨sub_pos.mp l,sub_pos.mp m,n0⟩

/-- Equality in the normalized uncertainty test now also suffices,
provided the quadratic family is complete. -/
theorem equality_wins (ne : (blocks x).Nonempty)
    (q : ∀ i, Order raw 2 (G i)) (e : Ortho x G)
    (rep : ∀ b ∈ blocks x, ∀ f, Order raw 2 f → dot x (kernel G b) f = f b)
    (u : uncertainty x G ≤ r) : Wins x := by
  obtain ⟨F,o,h⟩ := one_linear ne
  exact Classical.byContradiction fun bad =>
    u.not_gt (uncertainty_product bad o h (by decide) q e rep).1

assert_kernel_only uncertainty_product
assert_kernel_only equality_wins
#print axioms uncertainty_product

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost

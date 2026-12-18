import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredRepeat

/-! # Sharp testing scale with fully interleaved Pauli feedback -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T] {Z : Type} [Fintype Z]
  {E : I → I → Prop} {n : ℕ} {r : Bool} {x y : Result} {v w : Bits I → ℂ}

theorem AdaptivePauli.stored_bounds (h : AdaptivePauli E n v w) (r : Bool) :
    (0 < lowerCost r ∧ 0 < upperCost r ∧ 0 < costScale r n) ∧
    (∀ (k : ℕ) (Z : Type) [Fintype Z] (x y : Result),
      Pool (Fin k) Z r v w x y → 2/3 ≤ success x y →
        lowerCost r * costScale r n ≤ x.copies ∧
        lowerCost r * costScale r n ≤ y.copies ∧
        lowerCost r * costScale r n ≤ (k:ℝ)) ∧
    (∀ k : ℕ, upperCost r * costScale r n ≤ (k:ℝ) →
      ∃ x y, Pool (Fin k) Bool r v w x y ∧ 2/3 ≤ success x y) := by
  refine ⟨cost_positive r n,?_,?_⟩
  · intro k Z _ x y p s
    simpa only [Fintype.card_fin] using h.pool_scale p s
  obtain ⟨W,p,b⟩ := h.reach_scale r
  exact fun k hk => (b k hk).pool p h.first.2.2.1 h.second.2.2.1

theorem AdaptivePauli.stored_advantage (h : AdaptivePauli E n v w) {t : ℝ}
    (p : Pool T Z r v w x y) (u : 0 ≤ t) (a : t ≤ x.accept-y.accept) :
    t^2 ≤ 2*branchMass r n*x.copies*(1+t) ∧
    t^2 ≤ 2*branchMass r n*y.copies*(1+t) ∧
    ((1-branchMass r n)^Fintype.card T)^2 + t^2 ≤ 1 := by
  have l := h.pool_ledger p
  have d := l.advantage u a
  have s := l.common
  refine ⟨d.1,d.2,le_trans (add_le_add ?_ (pow_le_pow_left₀ u a 2)) (signal_sq s.left s.right)⟩
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr (branchMass_le r n)) _) s.cap 2

assert_kernel_only AdaptivePauli.stored_bounds
assert_kernel_only AdaptivePauli.stored_advantage

end
end TetraStereo.Clar.Hidden

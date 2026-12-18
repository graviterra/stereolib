import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackInclusion

/-! # Arbitrary Pauli feedback leaves the optimal testing scale unchanged -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {r : Bool}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

/-- The same pair satisfies the limited-round hierarchy, and the sharp
Pauli bounds with any number of rounds. True means X/Z, false X/Y/Z. -/
structure AdaptivePauli (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ)
    : Prop extends Hierarchy E n v w where
  unlimited : ∀ r {j : ℕ} {Z : Type} [Fintype Z] (L : (Sites I → Z) → Sites I → Z → Bra),
    Route.Policy j (PauliRows r) L →
    variation (pathTable L v) (pathTable L w) ≤ Hidden.rate (paletteMode r)^n ∧
      rootLoss (pathTable L v) (pathTable L w) ≤ 2 * branchMass r n

theorem adaptive_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (h : l.Valid E) (pos : 0 < n) : AdaptivePauli E n (l.cat false) (l.cat true) :=
  ⟨hierarchy_layout h pos,fun _ {_ _} [_] _ p => l.pauli_all p⟩

theorem adaptive_pauli (pos : 0 < n) (h : Sextets E n) :
    ∃ v w, AdaptivePauli E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  letI := fj
  exact ⟨_,_,adaptive_layout e pos⟩

theorem adaptive_pauli_clar (pos : 0 < n) (h : ClarNumber E n) :
    ∃ v w, AdaptivePauli E n v w := adaptive_pauli pos h.1

theorem solid_adaptive_pauli (h : ℕ) (pos : 0 < h) :
    Hex.Solid (Torus.chart h) (Torus.cells h) ∧
    Fintype.card (Sites (Torus.Idx h)) = 50*h ∧
    ClarNumber (Torus.edge h) (7*h) ∧
    ∃ v w, AdaptivePauli (Torus.edge h) (7*h) v w :=
  ⟨Torus.solid h,Torus.sites h,Torus.clar h,
    adaptive_pauli_clar (Nat.mul_pos (by decide) pos) (Torus.clar h)⟩

theorem AdaptivePauli.pauli_loss (h : AdaptivePauli E n v w) (r : Bool) :
    PauliLoss r n v w := fun L p => (h.unlimited r L p).2

theorem AdaptivePauli.feedback_cost (h : AdaptivePauli E n v w)
    (p : PauliTest r v w k x y) (s : 2/3 ≤ success x y) : CoinCost r n k x y :=
  p.cost h.first.2.2.1 h.second.2.2.1 (h.pauli_loss r) s

theorem AdaptivePauli.feedback_scale (h : AdaptivePauli E n v w) (r : Bool) :
    (0 < lowerCost r ∧ 0 < upperCost r ∧ 0 < costScale r n) ∧
    (∀ k x y, PauliTest r v w k x y → 2/3 ≤ success x y →
      lowerCost r * costScale r n ≤ x.copies ∧ lowerCost r * costScale r n ≤ y.copies ∧
      lowerCost r * costScale r n ≤ (k:ℝ)) ∧
    ∃ W, Permit E (paletteMode r) W ∧
      ∀ k : ℕ, upperCost r * costScale r n ≤ (k:ℝ) → Enough W v w k :=
  ⟨cost_positive r n,fun _ _ _ p s =>
    p.scale h.first.2.2.1 h.second.2.2.1 (h.pauli_loss r) s,h.reach_scale r⟩

assert_kernel_only adaptive_pauli
assert_kernel_only adaptive_pauli_clar
assert_kernel_only solid_adaptive_pauli
assert_kernel_only AdaptivePauli.feedback_cost
assert_kernel_only AdaptivePauli.feedback_scale

end
end TetraStereo.Clar.Hidden

import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteProtocol
import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleRounds

/-! # The feedback hierarchy for a single pair of orthogonal drawn states -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

/-- Exponential copies for two unrestricted or three real or Pauli
rounds, three unrestricted rounds for one-copy success at least 3/4,
and four real rounds for exact discrimination. -/
structure Hierarchy (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ) :
    Prop extends Rounds E n v w where
  three_real : ∀ {Z : Type} [Fintype Z] (L : (Sites I → Z) → Sites I → Z → Bra),
    Route.Policy 3 RealFrames L → variation (pathTable L v) (pathTable L w) ≤ Route.bound ^ n
  three_pauli : ∀ L : Bits I → Sites I → Bool → Bra, Route.Policy 3 PauliFrames L →
    variation (pathTable L v) (pathTable L w) ≤ Route.bound ^ n
  three_effects : ∀ {Z : Type} [Fintype Z]
    (M : (Sites I → Z) → Sites I → Z → Quantum.Obs Bool), Route.Policy 3 RealEffects M →
    variation (pathRecord M v) (pathRecord M w) ≤ Route.bound ^ n
  limited : ∀ {k x y}, LimitedTest v w k x y → Budget (barrier ^ n) k x y

theorem hierarchy_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (h : l.Valid E) (pos : 0 < n) : Hierarchy E n (l.cat false) (l.cat true) :=
  ⟨rounds_layout h pos,fun _ p => l.real_frames p,fun _ p => l.pauli_frames p,
    fun _ p => l.real_effects p,fun t => l.limited_protocol pos t⟩

theorem hierarchy (pos : 0 < n) (h : Sextets E n) : ∃ v w, Hierarchy E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  letI := fj
  exact ⟨_,_,hierarchy_layout e pos⟩

theorem hierarchy_clar (pos : 0 < n) (h : ClarNumber E n) : ∃ v w, Hierarchy E n v w :=
  hierarchy pos h.1

theorem Hierarchy.limited_event (h : Hierarchy E n v w) (t : LimitedTest v w k x y) :
    |x.accept - y.accept| ≤ 1 - (1-barrier^n)^k := by
  have a := (h.limited t).exact_cost
  have u := (h.limited (t.complement h.first.2.2.1 h.second.2.2.1)).exact_cost
  simp only [Result.flip] at u
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Hierarchy.limited_cost (h : Hierarchy E n v w) (t : LimitedTest v w k x y)
    (s : 2/3 ≤ success x y) :
    barrier⁻¹ ^ n / 3 ≤ x.copies ∧ barrier⁻¹ ^ n / 3 ≤ y.copies ∧
    barrier⁻¹ ^ n / 3 ≤ (k:ℝ) := by
  have d := pow_pos barrier_pos n
  unfold success at s
  have step (z : ℝ) (u : 1 - barrier ^ n * z ≤ 1 - x.accept + y.accept) :
      barrier⁻¹ ^ n / 3 ≤ z := by
    rw [inv_pow,←one_div,div_right_comm]
    apply (div_le_iff₀ d).mpr
    linarith
  have p := h.limited t
  have a := step _ p.expected_left
  exact ⟨a,step _ p.expected_right,a.trans p.left.budget⟩

theorem solid_hierarchy (h : ℕ) (pos : 0 < h) :
    Hex.Solid (Torus.chart h) (Torus.cells h) ∧
    Fintype.card (Sites (Torus.Idx h)) = 50*h ∧
    ClarNumber (Torus.edge h) (7*h) ∧
    ∃ v w, Hierarchy (Torus.edge h) (7*h) v w :=
  ⟨Torus.solid h,Torus.sites h,Torus.clar h,
    hierarchy_clar (Nat.mul_pos (by decide) pos) (Torus.clar h)⟩

assert_kernel_only hierarchy
assert_kernel_only hierarchy_clar
assert_kernel_only Hierarchy.limited_event
assert_kernel_only Hierarchy.limited_cost
assert_kernel_only solid_hierarchy

end
end TetraStereo.Clar.Hidden

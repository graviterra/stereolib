import TetraStereo.Combinatorics.UniversalMolClarHiddenTriplePerfect
import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleUpper

/-! # A common orthogonal sextet pair with a strict within-copy round separation -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Triple
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

/-- The same two states are exponentially indistinguishable with two
parallel rounds, separated with a single three-round sample, and
distinguished perfectly by an all-real four-round sample. -/
structure Rounds (E : I → I → Prop) (n : ℕ) (v w : Bits I → ℂ) :
    Prop extends ThreeRound E n v w where
  four : ∃ s : Scheme (Sites I) 4, s.Valid ∧ s.Reality ∧
    ∃ D, winChance (schemeTable s v) (schemeTable s w) D = 1 ∧
      Perfect (schemeTable s v) (schemeTable s w) D

theorem rounds_layout {J : Type*} [Fintype J] {l : Layout I J n}
    (h : l.Valid E) (pos : 0 < n) : Rounds E n (l.cat false) (l.cat true) :=
  ⟨three_round_layout h pos,l.simultaneous realCircuit,l.simultaneous_valid realCircuit_valid,
    l.simultaneous_real realCircuit_reality,l.perfect_four pos⟩

theorem rounds (pos : 0 < n) (h : Sextets E n) : ∃ v w, Rounds E n v w := by
  obtain ⟨J,⟨fj⟩,l,e⟩ := arrange h
  letI := fj
  exact ⟨_,_,rounds_layout e pos⟩

theorem rounds_clar (pos : 0 < n) (h : ClarNumber E n) : ∃ v w, Rounds E n v w :=
  rounds pos h.1

theorem solid_rounds (h : ℕ) (pos : 0 < h) :
    Hex.Solid (Torus.chart h) (Torus.cells h) ∧
    Fintype.card (Sites (Torus.Idx h)) = 50*h ∧
    ClarNumber (Torus.edge h) (7*h) ∧
    ∃ v w, Rounds (Torus.edge h) (7*h) v w :=
  ⟨Torus.solid h,Torus.sites h,Torus.clar h,
    rounds_clar (Nat.mul_pos (by decide) pos) (Torus.clar h)⟩

assert_kernel_only rounds
assert_kernel_only rounds_clar
assert_kernel_only solid_rounds

end
end TetraStereo.Clar.Hidden

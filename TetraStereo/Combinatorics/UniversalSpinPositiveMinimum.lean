import TetraStereo.Combinatorics.UniversalSpinPositiveJoint

/-!
# Reading the actual minimum without a supplied level

These tests bind the energy internally. The two minima at different
controls need not be equal. Existence of a real character value follows
from the real trace recursion for the binary permutation action.
-/
namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Module Module.End LinearMap Equiv Binary Universal Lattice.Network

variable {α I : Type} [Fintype I] [LinearOrder I] [DecidableEq α]
    (J : I → I → Expr α) (s : Expr α) (g : Perm I) (z : Expr α)

def extend (i j : I) : Expr (Fin 1 ⊕ α) := (J i j).rename Sum.inr

def slot : Expr (Fin 1 ⊕ α) := .var (.inl 0)

omit [DecidableEq α] [Fintype I] [LinearOrder I] in
theorem weights_extend (a : Fin 1 → ℝ) (ρ : α → ℝ) :
    weights (extend J) (Sum.elim a ρ) = weights J ρ := by
  funext i j
  simp only [weights,extend,Expr.eval_rename]
  rfl

omit [DecidableEq α] in
theorem energy_real (D : Coupling I) : ((energy D).re : ℂ) = energy D := by
  apply Complex.ext
  · rfl
  · exact (lowest D).1.symm

def atCharacter : Formula α :=
  hide (characterF (extend J) slot g (z.rename Sum.inr))

def atJoint : Formula α :=
  hide (.and (groundF (extend J) slot)
    (jointF (extend J) slot (s.rename Sum.inr) (z.rename Sum.inr)))

theorem atCharacter_iff (ρ : α → ℝ) :
    (atCharacter J g z).Holds ρ ↔
      (∀ i j, weights J ρ (g i) (g j) = weights J ρ i j) ∧
      (z.eval ρ : ℂ) = reading (H (weights J ρ)) (energy (weights J ρ)) (action I g) := by
  simp only [atCharacter, hide_iff, character_iff, weights_extend, Lattice.bottom_eq (lowest _),
    slot, Expr.eval_rename, Expr.eval, Sum.elim_inl]
  constructor
  · rintro ⟨a,inv,e,h⟩
    rw [e] at h
    exact ⟨inv,h⟩
  · rintro ⟨inv,h⟩
    exact ⟨fun _ => (energy (weights J ρ)).re, inv, energy_real _, by rw [energy_real]; exact h⟩

theorem atJoint_iff (ρ : α → ℝ) :
    (atJoint J s z).Holds ρ ↔ z.eval ρ =
      (finrank ℂ (eigenspace (H (weights J ρ)) (energy (weights J ρ)) ⊓
        eigenspace (HalfSpin.casimir (basis I)) (s.eval ρ : ℂ) :
          Submodule ℂ (Space I)) : ℝ) := by
  simp only [atJoint, hide_iff, Formula.Holds, ground_iff, weights_extend,
    Lattice.bottom_eq (lowest _), joint_iff, slot, Expr.eval_rename, Expr.eval, Sum.elim_inl]
  constructor
  · rintro ⟨a,e,h⟩
    rw [e, weights_extend, Expr.eval_rename] at h
    exact h
  · intro h
    exact ⟨fun _ => (energy (weights J ρ)).re, energy_real _, by
      rw [energy_real, weights_extend, Expr.eval_rename]
      exact h⟩

omit [DecidableEq α] in
theorem real_character (ρ : α → ℝ) (inv : ∀ i j, weights J ρ (g i) (g j) = weights J ρ i j) :
    ∃ r : ℝ, (r : ℂ) = reading (H (weights J ρ)) (energy (weights J ρ)) (action I g) := by
  let D := weights J ρ
  let b := (energy D).re
  let σ := Sum.elim (fun _ : Fin 1 => b) ρ
  let T := shift (H D) b
  have hm (i : ℕ) :
      ((ordinary (extend J) slot i).eval σ : ℂ) = moments T i := by
    rw [ordinary_eval, show weights (extend J) σ = D from weights_extend J _ _]
    rfl
  have ht (i : ℕ) : ((wordMoment (extend J) slot i g).eval σ : ℂ) =
      trace ℂ (Space I) (action I g * T ^ i) := by
    rw [wordMoment_eval]
    change trace ℂ (Space I) (action I g * shift (H (weights (extend J) σ)) b ^ i) = _
    rw [show weights (extend J) σ = D from weights_extend J _ _]
  have hu : Commute (H D) (action I g) :=
    (HalfSpin.exchange_invariant (basis I) (action I) (act I)
      (fun i j => (D i j : ℂ)) g (fun i j => congrArg Complex.ofReal (inv i j))).symm
  have ok : Bottom (H D) (b : ℂ) := (Lattice.bottom_eq (lowest D) _).mpr (energy_real D)
  obtain ⟨a,ha⟩ := (ground_test T _ hm (Lattice.size_eq (basis I))).mpr
    ((positive_iff _ (symmetric D) b).mpr ok)
  have h := trace_test T _ hm (shift_symm _ b (symmetric D)) (Lattice.size_eq (basis I))
    _ _ ht ha
  rw [show T = shift (H D) b from rfl, shift_read _ (symmetric D) _ _ hu,
    show (b : ℂ) = energy D from energy_real D] at h
  exact ⟨_,h⟩

assert_kernel_only atCharacter_iff
assert_kernel_only atJoint_iff
assert_kernel_only real_character

end TetraStereo.Combinatorics.SpinReturn.Positive

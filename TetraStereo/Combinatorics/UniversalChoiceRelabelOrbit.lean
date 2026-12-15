import TetraStereo.Combinatorics.UniversalChoiceRelabel

/-!
# Orbit cardinality with all permutations and reflections admitted

The equivalence relation is defined on unrestricted placements and
only then restricted to the realized image. The constraints need not
be invariant under arbitrary atom permutations or reflections.
-/
namespace TetraStereo.Combinatorics.Universal.Choice

open Set Cardinal
open Cell UniversalStereo HexagonCage

variable {I : Type} {x y z : XYZ I → ℝ}

theorem relabelled.refl (x : XYZ I → ℝ) : relabelled x x :=
  ⟨Equiv.refl I,LinearIsometryEquiv.refl ℝ _,0,fun _ => add_zero _⟩

theorem relabelled.symm (h : relabelled x y) : relabelled y x := by
  obtain ⟨σ,R,b,e⟩ := h
  refine ⟨σ.symm,R.symm,-R.symm b,fun i => ?_⟩
  have match' := e (σ.symm i)
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at match'
  rw [← match',map_add,LinearIsometryEquiv.symm_apply_apply,add_neg_cancel_right]
  rfl

theorem relabelled.trans (h : relabelled x y) (k : relabelled y z) : relabelled x z := by
  obtain ⟨σ,R,b,e⟩ := h
  obtain ⟨τ,S,c,f⟩ := k
  refine ⟨σ.trans τ,R.trans S,S b+c,fun i => ?_⟩
  change S (R (decode x i)) + (S b + c) = decode z (τ (σ i))
  rw [← add_assoc,← map_add,e]
  exact f (σ i)

def motionOrbits (I : Type) : Setoid (XYZ I → ℝ) where
  r := relabelled
  iseqv := ⟨relabelled.refl,fun h => h.symm,fun h k => h.trans k⟩

def unlabelledClass (x : XYZ I → ℝ) := Quotient.mk (motionOrbits I) x

theorem class_eq_iff : unlabelledClass x = unlabelledClass y ↔ relabelled x y :=
  ⟨Quotient.exact,@Quotient.sound _ (motionOrbits I) x y⟩

variable [DecidableEq I] [Fintype I] {atoms : List I} (full : ∀ i, i ∈ atoms)
include full

theorem unlabelled_count (cs : List (Constraint I)) :
    match countShapes atoms cs with
    | some n => #(unlabelledClass '' domain (compile atoms cs)) ≤ (n : Cardinal)
    | none => #(unlabelledClass '' domain (compile atoms cs)) = 𝔠 := by
  cases e : countShapes atoms cs with
  | some n =>
    exact label_fixed full unlabelledClass
      (fun _ _ _ _ m => class_eq_iff.mpr (proper_relabelled m)) e
  | none =>
    exact label_moving full unlabelledClass
      (fun _ _ _ _ h => (class_eq_iff.mp h).support) e

assert_kernel_only class_eq_iff
assert_kernel_only unlabelled_count

end TetraStereo.Combinatorics.Universal.Choice

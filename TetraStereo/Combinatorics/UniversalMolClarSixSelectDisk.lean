import TetraStereo.Combinatorics.UniversalMolClarSixSelectForms

/-! # Recovering every disk by two entries of one setting
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Six.Selection
open scoped Classical ComplexConjugate
noncomputable section

abbrev Detector := Sites Idx → ℂ
def output (w : Detector) (a : State) (D : Obs State) := pair D (Product.effect (setting w a))

theorem real_pencil :
    ∃ t : Knobs, pair (block 0 0 1) (tens (cell ∘ ratios false t)) ≠ 0 := by
  by_contra! h
  have u : Together false (block 0 0 1) 0 := by
    intro t
    rw [h]
    simp [Quantum.pair]
  apply real_visible
  intro t
  let L := Function.update (cell ∘ ratios false t) pivot (eye : Obs Bool)
  have g (i) : Quantum.Sym (L i) := by
    by_cases p : i = pivot
    · rw [show L i = eye by simp [L,p]]
      simp [Quantum.Sym,eye]
    rw [show L i = cell (ratios false t i) by simp [L,p]]
    exact cell_sym _ _
  rw [held,u.lift L (fun i => symmetric _ (g i))]
  simp [Quantum.pair]

theorem real_disk :
    ∃ t : Knobs, ∀ (x y : ℝ) (z w : ℂ),
      output (ratios false t) (first Idx) (block x y z) =
        output (ratios false t) (first Idx) (block x y w) → z.re = w.re := by
  obtain ⟨t,d⟩ := real_pencil
  refine ⟨t,fun x y z w e => ?_⟩
  rw [output,output,lab_iff,first_eq] at e
  exact determined_re d (sym_im (fun _ => cell_sym _ _)) e

theorem two_disk :
    ∃ t : Knobs, ∀ (x y : ℝ) (z w : ℂ),
      output (wing pivot t) (first Idx) (block x y z) =
        output (wing pivot t) (first Idx) (block x y w) →
      output (wing pivot t) (second pivot) (block x y z) =
        output (wing pivot t) (second pivot) (block x y w) → z = w := by
  obtain ⟨t,d,e⟩ := visible
  refine ⟨t,fun x y z w a b => ?_⟩
  have p := joint_split (j := pivot) (t := t)
    (D := block x y z) (E := block x y w) a b
  have r := determined_re d (hold_eye t) p.1
  exact Complex.ext r (determined_im e r p.2)

assert_kernel_only real_disk
assert_kernel_only two_disk
end
end TetraStereo.Clar.Patch50.Rigidity

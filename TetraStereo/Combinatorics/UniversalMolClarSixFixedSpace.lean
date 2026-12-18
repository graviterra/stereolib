import TetraStereo.Combinatorics.UniversalMolClarSixFixedEquations
import TetraStereo.Combinatorics.UniversalMolClarSixDirections

/-! # Nine independent directions missed at the designated X pair -/
namespace TetraStereo.Clar.Patch50.FixedPair
open Six Quantum Cell
open scoped Classical
noncomputable section

abbrev Wide := Branch ⊕ Fin 3
def spike (j : Fin 39) : Param := Pi.single j 1

def extra : Fin 3 → Param :=
  ![(4:ℝ) • spike 10 + spike 32 - (spike 9 + (4:ℝ) • spike 33),
    (4:ℝ) • spike 8 + spike 20 - (spike 7 + (4:ℝ) • spike 21),
    (16:ℝ) • spike 16 + (4:ℝ) • spike 18 + (4:ℝ) • spike 22 - ((16:ℝ) • spike 17 + spike 24)]

def pivot : Fin 3 → Fin 39 := ![10,8,16]
def hidden : Wide → Param := Sum.elim move extra

theorem apart : ∀ (i : Fin 3) (j : Branch), pivot i ≠ first j ∧ pivot i ≠ second j := by
  decide +kernel

theorem outside : ∀ j, second j ≠ 10 ∧ second j ≠ 32 ∧ second j ≠ 9 ∧ second j ≠ 33 ∧
    second j ≠ 8 ∧ second j ≠ 20 ∧ second j ≠ 7 ∧ second j ≠ 21 ∧ second j ≠ 16 ∧
    second j ≠ 18 ∧ second j ≠ 22 ∧ second j ≠ 17 ∧ second j ≠ 24 := by decide +kernel

theorem extra_off (i : Fin 3) (j : Branch) : extra i (second j) = 0 := by
  obtain ⟨a,b,c,d,e,f,g,h,p,q,r,s,t⟩ := outside j
  fin_cases i <;> simp [extra,spike,a,b,c,d,e,f,g,h,p,q,r,s,t]

theorem hidden_inj : Function.Injective (combine hidden) := by
  apply combine_inj (Sum.elim second pivot)
  · rintro (i|i)
    · have r : ratio i ≠ 0 := by cases i <;> norm_num [ratio]
      simp [hidden,move,(separated i i).1,r]
    fin_cases i <;> simp +decide [hidden,extra,pivot,spike]
  rintro (i|i) (j|j) h
  · have n : i ≠ j := fun k => h (congrArg Sum.inl k)
    simp [hidden,move,(separated i j).1,(separated i j).2 n]
  · simp [hidden,move,(apart j i).1,(apart j i).2]
  · exact extra_off i j
  have n : i ≠ j := fun k => h (congrArg Sum.inr k)
  fin_cases i <;> fin_cases j <;> simp +decide [hidden,extra,pivot,spike] at n ⊢

assert_kernel_only hidden_inj
end
end TetraStereo.Clar.Patch50.FixedPair

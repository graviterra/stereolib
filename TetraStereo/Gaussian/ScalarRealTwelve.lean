import TetraStereo.Gaussian.ScalarRealIdentification
import TetraStereo.Gaussian.ScalarCopiesTwelve
import TetraStereo.Gaussian.ScalarCopiesClassify

/-!
# Graviterra — three exact classifications and a sharp loss by sampling

All statements concern one shared-cut diagram on the original vectors.
The vector orbit remembers support, the real law remembers unordered
visible weights, and projected scores remember the labeled weights.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarIteration MeasureTheory
variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

section
variable [Module ℚ (V (Copies n) u hu)]
  {s t r w : Finset (Copies n)}
local notation "D" => shared n u hu
local notation "T" => ranked (model (Copies n) u hu)
local notation "X₀" => tripleAction u hu s t
local notation "Y₀" => tripleAction u hu r w

def realMeasure (s t : Finset (Copies n)) :=
  History.law D (tripleAction u hu s t) (raw n u hu).inside (raw n u hu).closed
    (triple_keep n u hu s t)

theorem measure_formula (dis : Disjoint s t) :
    realMeasure n u hu s t = RealDegree.componentLaw (fraction s) + RealDegree.componentLaw (fraction t) :=
  (concrete n u hu s t dis).real_law (raw n u hu).inside (raw n u hu).closed
    (raw n u hu).linear (triple_keep n u hu s t)

theorem three_levels (dis : Disjoint s t) (dis' : Disjoint r w) :
    (Similar X₀ Y₀ ↔ Set.range (colour s t) = Set.range (colour r w)) ∧
    (realMeasure n u hu s t = realMeasure n u hu r w ↔
      (fraction s = fraction r ∧ fraction t = fraction w) ∨
      (fraction s = fraction w ∧ fraction t = fraction r)) ∧
    (Agrees T D X₀ Y₀ ↔ fraction s = fraction r ∧ fraction t = fraction w) := by
  have f := classify n u hu dis dis'
  exact ⟨f.1,(concrete n u hu s t dis).law_iff (raw n u hu).inside (raw n u hu).closed
    (raw n u hu).linear (triple_keep n u hu s t) (concrete n u hu r w dis')
    (triple_keep n u hu r w),f.2⟩

end

namespace Twelve

variable [Module ℚ (V (Copies 11) u hu)]
local notation "μ₁" => realMeasure 11 u hu a₁ b₁
local notation "μ₂" => realMeasure 11 u hu a₂ b₂

theorem first_measure :
    μ₁ = ENNReal.ofReal (5/6) • Measure.dirac (12/5 : ℝ) := by
  rw [measure_formula 11 u hu apart₁,a₁_value,b₁_value,RealDegree.componentLaw,
    ← add_smul,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem second_measure :
    μ₂ = ENNReal.ofReal (1/2) • Measure.dirac (2 : ℝ) +
      ENNReal.ofReal (1/3) • Measure.dirac (3 : ℝ) := by
  rw [measure_formula 11 u hu apart₂,a₂_value,b₂_value,RealDegree.componentLaw,RealDegree.componentLaw]
  norm_num

theorem real_separation :
    μ₁ ≠ μ₂ ∧ (law u hu a₁ b₁).infinity = 1/6 ∧ (law u hu a₂ b₂).infinity = 1/6 := by
  rw [ne_eq,(three_levels 11 u hu apart₁ apart₂).2.1]
  have e {s t : Finset (Copies 11)} (h : Disjoint s t) :
      (law u hu s t).infinity = 1-fraction s-fraction t :=
    (concrete 11 u hu s t h).infinite (raw 11 u hu).inside (raw 11 u hu).closed
      (raw 11 u hu).linear (triple_keep 11 u hu s t)
  rw [e apart₁,e apart₂,a₁_value,b₁_value,a₂_value,b₂_value]
  norm_num

#print axioms measure_formula
#print axioms three_levels
#print axioms first_measure
#print axioms second_measure
#print axioms real_separation

end Twelve
end Graviterra.Gaussian.Cycle
end

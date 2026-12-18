import TetraStereo.Combinatorics.UniversalMolClarSixRankQuotient

/-! # Differentiating a simple transcendental extension
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial IntermediateField AdjoinSimple

variable (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (x : E)

theorem fraction (y : K⟮x⟯) :
    ∃ p q : K[X], aeval (gen K x) q ≠ 0 ∧ aeval (gen K x) p = y * aeval (gen K x) q := by
  rcases eq_or_ne y 0 with h|h
  · exact ⟨0,1,by simp,by simp [h]⟩
  obtain ⟨p,q,f⟩ := (mem_adjoin_simple_iff K _).mp y.property
  have g : y = aeval (gen K x) p / aeval (gen K x) q := by
    apply Subtype.ext
    change (y:E) = ((aeval (gen K x) p : K⟮x⟯) : E) / ((aeval (gen K x) q : K⟮x⟯) : E)
    rw [← aeval_coe,← aeval_coe]
    exact f
  have k : aeval (gen K x) q ≠ 0 := fun e => h (by rw [g,e,div_zero])
  exact ⟨p,q,k,((eq_div_iff k).mp g).symm⟩

theorem has_slope (y : K⟮x⟯) : ∃ d, Slope K (gen K x) y d := by
  obtain ⟨p,q,h,g⟩ := fraction K x y
  refine ⟨(aeval (gen K x) (derivative p) - y * aeval (gen K x) (derivative q)) /
    aeval (gen K x) q,p,q,h,g,?_⟩
  rw [div_mul_cancel₀ _ h,sub_add_cancel]

variable {K x}

theorem gen_trans (t : Transcendental K x) : Transcendental K (gen K x) :=
  fun h => t (isAlgebraic_iff.mp h)

theorem simple_differential (t : Transcendental K x) :
    ∃ D : Differential K⟮x⟯, D.deriv (gen K x) = 1 ∧
      ∀ a : K, D.deriv (algebraMap K K⟮x⟯ a) = 0 := by
  choose d a using has_slope K x
  have u := gen_trans t
  have z : d 0 = 0 := (a 0).unique u (by simpa using constant K (gen K x) 0)
  have o : d 1 = 0 := (a 1).unique u (by simpa using constant K (gen K x) 1)
  let f : K⟮x⟯ →+ K⟮x⟯ := {
    toFun := d
    map_zero' := z
    map_add' := fun m n => (a _).unique u ((a m).add (a n)) }
  let D : Differential K⟮x⟯ :=
    ⟨⟨f.toIntLinearMap,o,fun m n => (a _).unique u ((a m).mul (a n))⟩⟩
  exact ⟨D,(a _).unique u (variable_slope K _),fun r => (a _).unique u (constant K _ r)⟩

assert_kernel_only simple_differential
end
end TetraStereo.Clar.Six.Rank

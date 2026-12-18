import TetraStereo.Combinatorics.UniversalMolClarSixRankUniversal

/-! # More than seven quarter-dimensions of generic product probes leave only conjugation
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Frame

variable {I H K : Type*} [Fintype I] [Fintype H] [Fintype K]
  {F : (I → ℂ) →ₗ[ℂ] Curve.Vector H} {x y : I → ℂ} {S B : Finset ℂ}

def coefficientSet (F : (I → ℂ) →ₗ[ℂ] Curve.Vector H) : Finset ℂ := insert Complex.I (constants F)

def probe (Z : K × Coord H → ℝ) (k : K) := raw (slot Z k)

def Phase (x y : I → ℂ) := ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y

omit [Fintype I] in
open Polynomial in
theorem factor_phase (i : Function.Injective F) (r : RealProducts (F x) (F y))
    (h : ¬ Free (rep F x) (rep F y)) : Phase x y := by
  have j : Function.Injective (rep F) := tensor_inj.comp i
  have e : Curve.axis (rep F x) = Curve.axis (rep F y) := axis_equation r
  by_cases u : rep F y = 0
  · rw [u] at e
    exact ⟨1,map_one _,by rw [one_smul];exact j ((axis_zero e).trans u.symm)⟩
  obtain ⟨c,t⟩ := proportional_left h u
  obtain ⟨z,g⟩ := vertical u
  have v := common_axis e z
  rw [t,eval_mul,eval_C,map_mul] at v
  refine ⟨c,mul_right_cancel₀ (Complex.normSq_eq_zero.not.mpr (g _ rfl))
    (v.trans (one_mul _).symm),j ?_⟩
  rw [t,map_smul,C_mul']

omit [Fintype I] in
theorem real_flip (a : RealBasis F) (r : RealProducts (F x) (F y)) :
    RealProducts (F x) (F (flip y)) := by
  intro w h
  rw [r w h,code_flip a]
  have b : response H (flip (F y)) w = conj (response H (F y) w) := by
    simp only [response_at,map_sum,map_mul,map_prod,h,flip]
  rw [event,event,b,Complex.normSq_conj]

theorem dichotomy (a : RealBasis F) (i : Function.Injective F)
    (p : 7*Fintype.card I < 4*Fintype.card K) (b : Indep B)
    (u : B ⊆ coefficientSet F) (c : Covers B (coefficientSet F))
    {Z : K × Coord H → ℝ} (g : Generic B Z)
    (r : RealProducts (F x) (F y))
    (e : ∀ k, event (probe Z k) (F x) = event (probe Z k) (F y)) :
    Phase x y ∨ Phase x (flip y) := by
  by_cases m : Free (rep F x) (rep F y)
  swap
  · exact Or.inl (factor_phase i r m)
  by_cases n : Free (rep F x) (rep F (flip y))
  swap
  · exact Or.inr (factor_phase i (real_flip a r) n)
  have t : constants F ⊆ coefficientSet F := subset_insert _ _
  obtain ⟨U,s,q⟩ := ambiguity a i t c b r m n
  obtain ⟨k,v⟩ := unused_block g (u.trans subset_union_left) s (by omega)
  obtain ⟨l,h⟩ := signals_defined a t x y
  exact (all_products (universal (mem_union_left _ (mem_insert_self _ _))
    l h v (e k)) m).elim

assert_kernel_only dichotomy
end
end TetraStereo.Clar.Six.Rank

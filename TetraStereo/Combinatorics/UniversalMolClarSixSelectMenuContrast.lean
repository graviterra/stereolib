import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuSubspace

/-! # Bilinear skew contrasts with an extra dot product
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {H T : Type*}

theorem transpose (x y : RVec H) : skew x y = -(skew y x) := by
  funext s t
  simp only [skew,LinearMap.coe_mk,AddHom.coe_mk,Pi.neg_apply]
  ring

theorem left_scale (x y : RVec H) (r : ℝ) : skew (r • x) y = r • skew x y := by
  rw [transpose,map_smul,transpose x,smul_neg]

variable [Fintype H]

theorem symmetry (x y : RVec H) : against x y = against y x := by
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem dot_scale (x y : RVec H) (r : ℝ) : against (r • x) y = r • against x y := by
  rw [symmetry,map_smul,symmetry x]

def contrast (L : T → Reading H) (z : RVec H × RVec H) : RVec (Option T) :=
  fun i => i.elim (against z.1 z.2) (fun j => L j (skew z.1 z.2))

theorem neg_first (L : T → Reading H) (x y : RVec H) :
    contrast L (-x,y) = -contrast L (x,y) := by
  funext i
  cases i with
  | none =>
    change against (-x) y = -against x y
    rw [symmetry,map_neg,symmetry x]
  | some j =>
    change L j (skew (-x) y) = -L j (skew x y)
    rw [transpose,map_neg,transpose x,map_neg,map_neg]

theorem neg_second (L : T → Reading H) (x y : RVec H) :
    contrast L (x,-y) = -contrast L (x,y) := by
  funext i
  cases i <;> simp [contrast]

omit [Fintype H] in
theorem continuous_skew :
    Continuous (fun z : RVec H × RVec H => skew z.1 z.2) := by
  have a (i : H) : Continuous (fun z : RVec H × RVec H => (z.1 i : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
  have b (i : H) : Continuous (fun z : RVec H × RVec H => (z.2 i : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)
  exact continuous_pi fun s => continuous_pi fun t =>
    continuous_const.mul (((a s).mul (b t)).sub ((b s).mul (a t)))

theorem continuous_contrast (L : T → Reading H) : Continuous (contrast L) := by
  apply continuous_pi
  rintro (_|j)
  · exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  exact (L j).continuous_of_finiteDimensional.comp continuous_skew

assert_kernel_only continuous_contrast
assert_kernel_only neg_first
assert_kernel_only neg_second
end
end TetraStereo.Clar.Six.Menu

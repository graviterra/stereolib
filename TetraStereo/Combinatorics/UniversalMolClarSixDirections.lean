import TetraStereo.Combinatorics.UniversalMolClarSixFive
import TetraStereo.Combinatorics.UniversalMolClarSixDimension

/-! # A six-dimensional section with constant five-site reductions -/
namespace TetraStereo.Clar.Patch50.Cell
open Finset Six Quantum Triples
open scoped Classical
noncomputable section

def slopeMap (w : Word50) : Param →ₗ[ℝ] ℂ where
  toFun x := slope x w
  map_add' x y := by simp [slope,add_mul,sum_add_distrib]
  map_smul' t x := by simp [slope,←Complex.coe_smul,←mul_sum,mul_assoc]

theorem slope_single (w : Word50) (i : Fin 39) :
    slopeMap w (Pi.single i 1) = (trade i).delta w := by
  change slope _ _ = _
  rw [slope,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ ne
  simp [ne]

section
variable {U : Type*} [Fintype U] {d : U → Param}

def combine (d : U → Param) : (U → ℝ) →ₗ[ℝ] Param where
  toFun x := ∑ i, x i • d i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' t x := by simp [smul_sum,smul_smul]

theorem combine_inj (point : U → Fin 39) (diag : ∀ i, d i (point i) ≠ 0)
    (off : ∀ i j, i ≠ j → d i (point j) = 0) : Function.Injective (combine d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  funext i
  have e := congrFun h (point i)
  simp only [combine,LinearMap.coe_mk,AddHom.coe_mk,sum_apply,Pi.smul_apply,smul_eq_mul,
    Pi.zero_apply] at e
  rw [sum_eq_single_of_mem i (mem_univ _)] at e
  · exact (mul_eq_zero.mp e).resolve_right (diag i)
  exact fun j _ ne => by rw [off j i ne,mul_zero]

theorem combine_zero {w : Word50} (h : ∀ i, slopeMap w (d i) = 0) (x : U → ℝ) :
    slope (combine d x) w = 0 := by
  change slopeMap w (combine d x) = 0
  simp only [combine,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,h,smul_zero,sum_const_zero]

end

abbrev Branch := Fin 3 ⊕ Fin 3
def first : Branch → Fin 39 := Sum.elim aa aa
def second : Branch → Fin 39 := Sum.elim ab bb
def ratio : Branch → ℝ := Sum.elim (fun _ => 4) (fun _ => 1)

def move (i : Branch) : Param :=
  (Pi.single (first i) 1 : Param) - ratio i • (Pi.single (second i) 1 : Param)

theorem separated : ∀ i j, second j ≠ first i ∧ (i ≠ j → second j ≠ second i) := by
  decide +kernel

theorem move_inj : Function.Injective (combine move) := by
  apply combine_inj second
  · intro i
    have r : ratio i ≠ 0 := by cases i <;> norm_num [ratio]
    simp [move,(separated i i).1,r]
  intro i j h
  simp [move,(separated i j).1,(separated i j).2 h]

theorem move_zero (w : Word50) (l : weight w ≤ 5) (i : Branch) : slopeMap w (move i) = 0 := by
  rw [move,map_sub,map_smul,slope_single,slope_single,←Complex.coe_smul,smul_eq_mul]
  cases i with
  | inl k =>
    simp only [first,second,ratio,Sum.elim_inl,Complex.ofReal_ofNat]
    exact sub_eq_zero.mpr (Triples.low k w l).1
  | inr k =>
    simp only [first,second,ratio,Sum.elim_inr,Complex.ofReal_one,one_mul]
    exact sub_eq_zero.mpr (Triples.low k w l).2

theorem keep_five : Preserves (UpTo 5 center) (combine move) :=
  fun x h => h.low fun w l => combine_zero (move_zero w l) x

assert_kernel_only move_inj
assert_kernel_only keep_five
end
end TetraStereo.Clar.Patch50.Cell

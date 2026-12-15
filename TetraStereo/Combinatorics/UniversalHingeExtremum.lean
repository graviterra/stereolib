import TetraStereo.Combinatorics.UniversalHingeSix
import TetraStereo.Combinatorics.UniversalHingeArcGeometry

/-!
# Exact six-point extremum for positive width and outer radius in three dimensions

Both distances within each part and distances between parts count
toward the separation. There are no bridge atoms in this statement.
Only the nine distances between parts have a prescribed upper bound.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

namespace Gap
open Tolerance

def Separated (R h s : ℝ) :=
  ∃ p : Label → V, Function.Injective p ∧
    (∀ i j, ‖p (false,i)-p (true,j)‖^2 ∈ Set.Icc (R^2-h^2) (R^2)) ∧
    ∀ i j, i ≠ j → s ≤ ‖p i-p j‖^2

theorem maximum {R h s : ℝ} (rp : 0 < R) (hp : 0 < h) (hs : 0 ≤ s) :
    Separated R h s ↔ s ≤ 2*R*min h (R/2)-(min h (R/2))^2 := by
  constructor
  · rintro ⟨p,_,b,d⟩
    have part (e : Bool) (i j : Fin 3) (n : i ≠ j) : Real.sqrt s ≤ ‖p (e,i)-p (e,j)‖ :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt hs]; exact d _ _ (by simp [n])) (norm_nonneg _)
    rcases le_total h (R/2) with le|le
    · rw [min_eq_left le,← Real.sq_sqrt hs]
      exact shell (fun i => p (false,i)) (fun i => p (true,i)) R h _
        (Real.sqrt_nonneg s) hp.le (by linarith) b (part _) (part _)
    have g := global (fun i => p (false,i)) (fun i => p (true,i)) R _
      (Real.sqrt_nonneg s) rp.le (fun i j => by
        rw [Real.sq_sqrt hs]
        exact ⟨d _ _ (by simp),(b i j).2⟩) (part _) (part _)
    rw [Real.sq_sqrt hs] at g
    rw [min_eq_right le]
    linarith
  intro bound
  let t := min h (R/2)
  have tp : 0 < t := lt_min hp (by positivity)
  have cap : 2*t ≤ R := by linarith [show t ≤ R/2 from min_le_right _ _]
  have le : t ≤ h := min_le_left _ _
  let x := Real.sqrt (2*R*t-2*t^2)
  have sq : x^2 = 2*R*t-2*t^2 :=
    Real.sq_sqrt (by nlinarith [mul_le_mul_of_nonneg_right cap tp.le])
  have f := arc_pairwise sq tp cap
  refine ⟨arc R t x,?_,?_,fun i j n => bound.trans (f i j n)⟩
  · intro i j m
    by_contra neq
    have d := f i j neq
    rw [m,sub_self,norm_zero] at d
    nlinarith [mul_le_mul_of_nonneg_right cap tp.le]
  intro i j
  have g := arc_range sq i j
  exact ⟨by nlinarith [g.1],g.2⟩

assert_kernel_only maximum
end Gap
end
end TetraStereo.Combinatorics.Universal.Hinge

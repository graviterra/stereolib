import TetraStereo.Combinatorics.UniversalMolClarSixRankCompletion

/-! # The universal supplement criterion for real-basis qubit codes
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Selection
variable {H : Type*} {w : Rows H}

def realize (w : Rows H) (u : Curve.Word H) : Rows H :=
  fun i b => let z := w i true / w i false; factor z * localRow z (u i) b

def normal (w : Rows H) (i : H) := factor (w i true / w i false) / w i false

theorem normal_ne (h : ∀ i, w i false ≠ 0) (i : H) : normal w i ≠ 0 := by
  refine div_ne_zero ?_ (h i)
  intro e
  have t := Selection.square (w i true / w i false)
  rw [e,mul_zero] at t
  exact weight_ne _ t.symm

theorem norm_eq (h : ∀ i, w i false ≠ 0) (i : H) (b : Bool) :
    realize w (fun _ => false) i b = normal w i * w i b := by
  cases b
  · simp [realize,normal,localRow,div_mul_cancel₀ _ (h i)]
  simp only [realize,normal,localRow,Bool.false_eq_true,if_false,if_true]
  ring

variable [Fintype H] {x y : Curve.Vector H}

theorem normalized (h : ∀ i, w i false ≠ 0) (x : Curve.Vector H) :
    event (realize w (fun _ => false)) x =
      Complex.normSq (∏ i, normal w i) * event w x := by
  rw [event,event,←map_mul]
  apply congrArg Complex.normSq
  rw [response_at,response_at,mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [norm_eq h,prod_mul_distrib,mul_assoc]

theorem normalize_tie (h : ∀ i, w i false ≠ 0)
    (v : event (realize w (fun _ => false)) x = event (realize w (fun _ => false)) y) :
    event w x = event w y := by
  rw [normalized h,normalized h] at v
  exact mul_left_cancel₀ (Complex.normSq_eq_zero.not.mpr
    (prod_ne_zero_iff.mpr fun i _ => normal_ne h i)) v

variable {I : Type*} [Fintype I] {F : (I → ℂ) →ₗ[ℂ] Curve.Vector H} {k : ℕ}

def ConjugateMenu (F : (I → ℂ) →ₗ[ℂ] Curve.Vector H) (k : ℕ) :=
  ∃ W : Fin k → Rows H, Separates F W

theorem criterion (a : RealBasis F) (i : Function.Injective F)
    (p : 7*Fintype.card I < 4*k) :
    LocalSupplement F k ↔ ConjugateMenu F k := by
  constructor
  · rintro ⟨B,_,_,v⟩
    refine ⟨fun j => B j (fun _ => false),fun x y r e => r.different
      (v x y r.left r.right (real_agree r) ?_)⟩
    intro j
    rw [product_score,product_score]
    exact e j
  rintro ⟨W,s⟩
  obtain ⟨Y,_,h,r⟩ := perturb_complete a i (by simpa using p) s isOpen_univ (Set.mem_univ _)
  refine ⟨fun j => realize (Y j),fun _ _ _ => rfl,
    fun _ _ _ _ => Selection.orthogonal _ _ _,?_⟩
  intro x y _ _ z e
  apply h x y z
  intro j
  apply normalize_tie (fun t => r j t false)
  rw [←product_score,←product_score]
  exact e j

assert_kernel_only criterion
end
end TetraStereo.Clar.Six.Rank

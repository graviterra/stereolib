import TetraStereo.Combinatorics.UniversalModePower
import TetraStereo.Combinatorics.UniversalModeSpectrum

/-! # Transfer any common quadratic observations into three dimensions

The only geometric restrictions used here are inequalities forbidding
affine dependencies on at most four labels. The source can be any real
inner product space, including spaces of dimension greater than three.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip Matrix
open scoped InnerProductSpace
noncomputable section

variable {I J : Type} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Quad (I : Type) := I × I × I × I

def xdir (p : I → E) (j : Quad I) := p j.2.1 - p j.1
def ydir (p : I → E) (j : Quad I) := p j.2.2.1 - p j.1
def zdir (p : I → E) (j : Quad I) := p j.2.2.2 - p j.1

def residual (p : I → E) (j : Quad I) (a b c : ℝ) :=
  a • xdir p j + b • ydir p j + c • zdir p j

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def NoNew (p : I → E) (y : I → F) :=
  ∀ (j : Quad I) (a b c : ℝ), residual y j a b c = 0 → residual p j a b c = 0

def Generic (f : I → I → ℝ) (u : I → V) :=
  ∀ (j : Quad I) (a b c : ℝ),
    a • project u (xdir f j) + b • project u (ydir f j) + c • project u (zdir f j) = 0 →
    ∀ i, a*xdir f j i+b*ydir f j i+c*zdir f j i = 0

def features (U : Matrix I I ℝ) (r : I → ℝ) (i m : I) := U i m * r m

theorem project_sub (u : I → V) (x y : I → ℝ) :
    project u (x-y) = project u x - project u y := by
  simp [project,sub_smul,Finset.sum_sub_distrib]

theorem residual_applyRows (U : Matrix I I ℝ) (v : I → E) (j : Quad I) (a b c : ℝ) :
    residual (applyRows U v) j a b c =
      ∑ i, (a*xdir U j i + b*ydir U j i + c*zdir U j i) • v i := by
  simp only [residual,xdir,ydir,zdir,applyRows,Pi.sub_apply,← Finset.sum_sub_distrib,
    Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by module)

variable [DecidableEq I] {U : Matrix I I ℝ}

theorem transfer (p : I → E) (inv : U * Uᵀ = 1) {u : I → V}
    (good : Generic (features U (fun i => ‖transform U p i‖)) u) :
    NoNew p (realize U (fun i => ‖transform U p i‖) u) := by
  intro j a b c h
  let v := transform U p
  have eq : applyRows U v = p := applyRows_inv inv p
  have k := good j a b c (by
    simp only [residual,xdir,ydir,zdir,realize_apply] at h
    simp only [xdir,ydir,zdir,project_sub]
    exact h)
  rw [← eq,residual_applyRows]
  refine Finset.sum_eq_zero fun i _ => ?_
  have zero : (a*xdir U j i+b*ydir U j i+c*zdir U j i) * ‖v i‖ = 0 := by
    have z := k i
    simp only [xdir,ydir,zdir,features,Pi.sub_apply] at z ⊢
    unfold v
    linear_combination z
  rcases mul_eq_zero.mp zero with e|e
  · rw [e,zero_smul]
  rw [norm_eq_zero.mp e,smul_zero]


theorem match_all (L : J → Matrix I I ℝ) (p : I → E)
    (orth : Uᵀ * U = 1) (w : J → I → ℝ)
    (eq : ∀ j, L j = U * diagonal (w j) * Uᵀ)
    {u : I → V} (unit : ∀ i, ‖u i‖ = 1) :
    ∀ j, energy (L j) (realize U (fun i => ‖transform U p i‖) u) = energy (L j) p := by
  intro j
  rw [energy_modes (eq j),energy_modes (eq j)]
  simp only [powers_realize orth _ unit]
  rfl

assert_kernel_only project_sub
assert_kernel_only residual_applyRows
assert_kernel_only transfer
assert_kernel_only match_all
end
end TetraStereo.Combinatorics.Universal.Mode

import TetraStereo.Combinatorics.UniversalStereo
import Mathlib.Tactic.FinCases

/-!
# A tetrahedral site with three interchangeable arms

These stars form a fixed placement. Only arm labels vary. The axis is
parallel to (1,1,1), and the parent bond and arm bonds have squared
lengths 3 and 3ρ² respectively. No energy or persistence is assumed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

abbrev Color := Fin 3

def top : V := !₂[1,1,1]

def ray : Color → V
  | 0 => !₂[1,-1,-1]
  | 1 => !₂[-1,1,-1]
  | 2 => !₂[-1,-1,1]

def center (K i : ℕ) : V := !₂[4*(K:ℝ)*i,4*(K:ℝ)*i,4*(K:ℝ)*i]
def foot (K i : ℕ) : V := center K i + top
def tip (K : ℕ) (ρ : ℝ) (i : ℕ) (a : Color) := center K i + ρ • ray a

abbrev Branch := Option Color
def axis : Branch → V
  | none => top
  | some a => ray a

def scale (ρ : ℝ) : Branch → ℝ
  | none => 1
  | some _ => ρ

def terminal (K : ℕ) (ρ : ℝ) (i : ℕ) (a : Branch) :=
  center K i + scale ρ a • axis a

abbrev Label := ℕ × Option Branch
def position (K : ℕ) (ρ : ℝ) : Label → V
  | (i, none) => center K i
  | (i, some a) => terminal K ρ i a

variable {K i j : ℕ} {ρ : ℝ}

theorem axis_sq (a : Branch) : ‖axis a‖^2 = 3 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  cases a with
  | none => norm_num [Matrix.cons_val_two,axis,top]
  | some a =>
    fin_cases a <;>
      norm_num [Matrix.cons_val_two,axis,ray]

theorem axis_dot {a b : Branch} (ne : a ≠ b) : ⟪axis a,axis b⟫_ℝ = -1 := by
  rcases a with _|a <;> rcases b with _|b
  · exact (ne rfl).elim
  · fin_cases b <;> norm_num [axis,top,ray,PiLp.inner_apply,Fin.sum_univ_succ]
  · fin_cases a <;> norm_num [axis,top,ray,PiLp.inner_apply,Fin.sum_univ_succ]
  fin_cases a <;> fin_cases b <;>
    first | exact (ne rfl).elim | norm_num [axis,ray,PiLp.inner_apply,Fin.sum_univ_succ]

theorem scale_pos (positive : 0 < ρ) (a : Branch) : 0 < scale ρ a := by
  cases a <;> simp [scale,positive]

theorem parent_sq (K i : ℕ) : ‖foot K i - center K i‖^2 = 3 := by
  rw [foot,add_sub_cancel_left]
  exact axis_sq none

theorem hydrogen_sq (K i : ℕ) (ρ : ℝ) (a : Color) : ‖tip K ρ i a - center K i‖^2 = 3*ρ^2 := by
  rw [tip,add_sub_cancel_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    show ‖ray a‖^2 = 3 from axis_sq (some a),mul_comm]

theorem tetra (positive : 0 < ρ) (K i : ℕ) {a b : Branch} (ne : a ≠ b) :
    Bend (.exactly (-1/3)) (terminal K ρ i a-center K i) (terminal K ρ i b-center K i) := by
  have same := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((axis_sq b).trans (axis_sq a).symm)
  have pos := mul_pos (scale_pos positive a) (scale_pos positive b)
  have le : 0 < scale ρ a * scale ρ b * 3 := mul_pos pos (by norm_num)
  have len : ‖scale ρ a • axis a‖ * ‖scale ρ b • axis b‖ = scale ρ a * scale ρ b * 3 := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (scale_pos positive a),abs_of_pos (scale_pos positive b),same]
    linear_combination scale ρ a * scale ρ b * axis_sq a
  simp only [terminal,add_sub_cancel_left,Bend,len,real_inner_smul_left,real_inner_smul_right,
    axis_dot ne,Band.exactly_iff]
  refine ⟨le,(div_eq_iff le.ne').mpr ?_⟩
  norm_num
  ring

def base (K i j : ℕ) : ℝ := 3 * (4*K*((i:ℝ)-j))^2

private theorem xyz (u v : V) :
    ‖u-v‖^2 = (u 0-v 0)^2 + (u 1-v 1)^2 + (u 2-v 2)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem reading (K : ℕ) (ρ : ℝ) (i j : ℕ) (a b : Color) :
    ‖tip K ρ i a - tip K ρ j b‖^2 = base K i j + if a=b then 0 else 8*ρ^2 := by
  rw [xyz]
  fin_cases a <;> fin_cases b <;>
    norm_num [tip,center,ray,base,Fin.ext_iff,Matrix.cons_val_two] <;> ring

assert_kernel_only parent_sq
assert_kernel_only hydrogen_sq
assert_kernel_only tetra
assert_kernel_only reading
end
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod

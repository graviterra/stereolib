import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.Tactic.FieldSimp

/-!
# A continuous planar step for a triangular fan

Use the directed radius and its positive quarter turn. The coefficient
of the latter includes the square root of the Gram determinant, which
vanishes at either flat limit. Only the current radius occurs in the
denominator.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open HexagonStrip
open scoped InnerProductSpace

noncomputable section

private def quarter (u : V) : V := !₂[-u 1,u 0,0]

private theorem quarter_orth (u : V) : ⟪u,quarter u⟫_ℝ = 0 := by
  simp [quarter,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

private theorem quarter_sq {u : V} (hu : u 2 = 0) : ‖quarter u‖^2 = ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    PiLp.inner_apply,PiLp.inner_apply]
  simp [quarter,Fin.sum_univ_succ,hu]
  ring

private def projection (r s l : ℝ) := (r^2+s^2-l^2)/2

def advance (u : V) (r s l : ℝ) : V :=
  let d := projection r s l
  (d/r^2) • u + (Real.sqrt (r^2*s^2-d^2)/r^2) • quarter u

private theorem step_data {u : V} {r s d h : ℝ} (hu : u 2 = 0) (len : ‖u‖ = r)
    (pr : 0 < r) (hs : h^2 = r^2*s^2-d^2) :
    let y := (d/r^2) • u + (h/r^2) • quarter u
    ‖y‖^2 = s^2 ∧ ⟪u,y⟫_ℝ = d := by
  dsimp only
  constructor
  · rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,quarter_orth,
      norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,
      sq_abs,quarter_sq hu,len]
    field_simp
    linear_combination r^2 * hs
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      quarter_orth,real_inner_self_eq_norm_sq,len]
    field_simp
    ring

theorem advance_spec {u : V} {r s l : ℝ}
    (hu : u 2 = 0) (len : ‖u‖ = r) (pr : 0 < r) (ps : 0 < s) (pl : 0 < l)
    (a : l ≤ r+s) (b : r ≤ s+l) (c : s ≤ r+l) :
    (advance u r s l) 2 = 0 ∧ ‖advance u r s l‖ = s ∧ ‖u - advance u r s l‖ = l := by
  have e : 4 * (r^2*s^2 - (projection r s l)^2) =
      (r+s+l)*(r+s-l)*(s+l-r)*(r+l-s) := by unfold projection; ring
  have pos : 0 ≤ r^2*s^2 - (projection r s l)^2 := by
    have g := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ r+s+l by positivity)
      (sub_nonneg.mpr a)) (sub_nonneg.mpr b)) (sub_nonneg.mpr c)
    linarith only [e,g]
  have h : ‖advance u r s l‖^2 = s^2 ∧ ⟪u,advance u r s l⟫_ℝ = projection r s l :=
    step_data hu len pr (Real.sq_sqrt pos)
  refine ⟨?_,(sq_eq_sq₀ (norm_nonneg _) ps.le).mp h.1,
    (sq_eq_sq₀ (norm_nonneg _) pl.le).mp ?_⟩
  · have flat : quarter u 2 = 0 := rfl
    simp [advance,hu,flat]
  rw [norm_sub_sq_real,h.1,h.2,len,projection]
  ring

private theorem quarter_cont {X : Type} [TopologicalSpace X] {u : X → V}
    (cu : Continuous u) : Continuous (fun x => quarter (u x)) := by
  unfold quarter
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  have c (k) := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp cu
  fin_cases i
  · exact (c 1).neg
  · exact c 0
  · exact continuous_const

theorem advance_cont {X : Type} [TopologicalSpace X] {u : X → V} {r s l : X → ℝ}
    (cu : Continuous u) (cr : Continuous r) (cs : Continuous s) (cl : Continuous l)
    (pr : ∀ x, 0 < r x) : Continuous fun x => advance (u x) (r x) (s x) (l x) := by
  have cd : Continuous (fun x => projection (r x) (s x) (l x)) := by
    unfold projection; fun_prop
  have nz (x) := pow_ne_zero 2 (pr x).ne'
  have ch := (((cr.pow 2).mul (cs.pow 2)).sub (cd.pow 2)).sqrt
  exact ((cd.div (cr.pow 2) nz).smul cu).add ((ch.div (cr.pow 2) nz).smul (quarter_cont cu))

assert_kernel_only advance_spec
assert_kernel_only advance_cont

end
end TetraStereo.Combinatorics.Universal.Flip.Cone

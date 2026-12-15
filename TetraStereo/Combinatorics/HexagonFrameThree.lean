import TetraStereo.Combinatorics.HexagonFrameBasis

/-!
# Three paths of length three force common boat poles

In the tetrahedral frame at X the endpoint vector C-X is a multiple of
the sum of the three starting directions. A middle step has inner product
5/3 with C-X. The shorter candidate violates the unit length of this step.
The longer candidate determines all three middle steps by equality.
-/

namespace TetraStereo.Combinatorics.HexagonFrame

open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {a b c : V}

private theorem middle_dot {X A U C : V}
    (ha : ‖A-X‖^2 = 1) (hu : ‖U-X‖^2 = 8/3)
    (hca : ‖C-A‖^2 = 8/3) (hcu : ‖C-U‖^2 = 1) :
    ⟪C-X,U-A⟫_ℝ = 5/3 := by
  rw [← sub_sub_sub_cancel_right C A X, norm_sub_sq_real] at hca
  rw [← sub_sub_sub_cancel_right C U X, norm_sub_sq_real] at hcu
  rw [← sub_sub_sub_cancel_right U A X, inner_sub_right]
  linarith only [ha, hu, hca, hcu]

private theorem axis {x z : V} (h : Tetra a b c)
    (ha : ‖z-a‖^2 = 8/3) (hb : ‖z-b‖^2 = 8/3) (hc : ‖z-c‖^2 = 8/3)
    (hx : ‖x‖^2 = 1) (hprod : ⟪z,x⟫_ℝ = 5/3) :
    z = (-5/3:ℝ) • fourth a b c := by
  rw [norm_sub_sq_real, real_inner_comm a z, h.aa] at ha
  rw [norm_sub_sq_real, real_inner_comm b z, h.bb] at hb
  rw [norm_sub_sq_real, real_inner_comm c z, h.cc] at hc
  let t : ℝ := (5 - 3 * ‖z‖^2)/2
  have hz : z = t • fourth a b c := by
    apply h.ext_inner <;>
      simp only [real_inner_smul_right, h.fourth.ac, h.fourth.bc, h.c_fourth, t] <;>
      linarith only [ha,hb,hc]
  have he : 2*t = 5 - 3 * ‖z‖^2 := by dsimp [t]; ring
  rw [hz, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h.fourth.cc] at he
  have ht : (t-1)*(t+5/3) = 0 := by linarith only [he]
  rcases mul_eq_zero.mp ht with h₁|h₂
  · have hs := sq_nonneg ‖z-x‖
    rw [norm_sub_sq_real, hprod, hx, hz, sub_eq_zero.mp h₁, one_smul, h.fourth.cc] at hs
    linarith only [hs]
  · rw [hz, show t = -5/3 by linarith only [h₂]]

private theorem middle {X A U C : V}
    (ha : ‖A-X‖^2 = 1) (hu : ‖U-X‖^2 = 8/3)
    (hca : ‖C-A‖^2 = 8/3) (hcu : ‖C-U‖^2 = 1)
    (hau : ‖U-A‖^2 = 1) (hc : ‖c‖^2 = 1)
    (hax : C-X = (-5/3:ℝ) • c) : U = X+((A-X)-c) := by
  have hd := middle_dot ha hu hca hcu
  rw [hax, real_inner_smul_left] at hd
  have hz : ‖c+(U-A)‖^2 = 0 := by
    rw [norm_add_sq_real, hc, hau]
    linarith only [hd]
  have hv := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  rw [show X+((A-X)-c) = U-(c+(U-A)) by abel, hv, sub_zero]

theorem Three.normal {X A U C Z B W Y : V} (h : Three X A U C Z B W Y) :
    ∃ a b c : V, Tetra a b c ∧ A = X+a ∧ B = X+b ∧ U = X+(a-c) ∧ Z = X+(b-c) ∧
      C = X+distal a b c true ∧ W = X+fourth a b c ∧ Y = X+(fourth a b c-c) := by
  have hf := Tetra.of_spans h.ax h.bx h.wx
    (by rw [sub_sub_sub_cancel_right]; exact h.ab)
    (by rw [sub_sub_sub_cancel_right]; exact h.aw)
    (by rw [sub_sub_sub_cancel_right]; exact h.bw)
  have hz := axis (z := C-X) hf
    (by rw [sub_sub_sub_cancel_right]; exact h.ca)
    (by rw [sub_sub_sub_cancel_right]; exact h.cb)
    (by rw [sub_sub_sub_cancel_right]; exact h.cw)
    h.ua (middle_dot h.ax h.ux h.ca h.cu)
  refine ⟨_,_,_,hf.fourth,by abel,by abel,
    middle h.ax h.ux h.ca h.cu h.ua hf.fourth.cc hz,
    middle h.bx h.zx h.cb h.cz h.zb hf.fourth.cc hz,?_,?_,?_⟩
  · simp only [distal, if_true, ← hz, add_sub_cancel]
  · rw [fourth_involutive]
    abel
  · rw [fourth_involutive]
    exact middle h.wx h.yx h.cw h.cy h.yw hf.fourth.cc hz

assert_kernel_only Three.normal

end
end TetraStereo.Combinatorics.HexagonFrame

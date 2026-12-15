import TetraStereo.Combinatorics.HexagonFrameBasis

/-!
# Two overlapping rings give just two choices per distal site

First align the two pairs of rail steps using the sum-of-squares identity.
The three-coordinate reconstruction then reduces each distal position to
one scalar t satisfying t (1 - t) = 0. No restriction on torsions is used.
-/

namespace TetraStereo.Combinatorics.HexagonFrame

open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {a b c : V}

theorem Tetra.solve_distal (h : Tetra a b c) {z : V}
    (ha : ‖z-a‖^2 = 8/3) (hb : ‖z-b‖^2 = 8/3) (hu : ‖z-(a-c)‖^2 = 1) :
    ∃ i : Bool, z = distal a b c i := by
  rw [norm_sub_sq_real, real_inner_comm a z, h.aa] at ha
  rw [norm_sub_sq_real, real_inner_comm b z, h.bb] at hb
  rw [norm_sub_sq_real, norm_sub_sq_real, h.ac, h.aa, h.cc,
    inner_sub_right, real_inner_comm a z, real_inner_comm c z] at hu
  let t : ℝ := (9*‖z‖^2 - 25) / 8
  have hz : z = t • (a+b) + ((2*t-5)/3) • c := by
    apply h.ext_inner <;>
      simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        h.aa, h.bb, h.cc, h.ab, h.ba, h.ac, h.ca, h.bc, h.cb, t] <;>
      linarith only [ha,hb,hu]
  have he : 8*t + 25 = 9*‖z‖^2 := by dsimp [t]; ring
  rw [hz, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, h.ac, h.bc, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    norm_add_sq_real, h.aa, h.bb, h.cc, h.ab] at he
  have ht : t * (1-t) = 0 := by linarith only [he]
  rcases mul_eq_zero.mp ht with h₀|h₁
  · refine ⟨true,?_⟩
    rw [hz, h₀]
    simp [distal]
  · refine ⟨false,?_⟩
    rw [hz, (sub_eq_zero.mp h₁).symm]
    simp only [distal, Bool.false_eq_true, if_false]
    module

variable {X A B U C Z W D Y : V}

theorem Two.align (h : Two X A B U C Z W D Y) :
    U-A = Z-B ∧ W-A = Y-B ∧ (U-A)+(W-A) = (A-X)+(B-X) := by
  have ha := HexagonAlignment.ideal_triad h.ax h.ua h.wa
    (by rw [sub_sub_sub_cancel_right]; exact h.uw)
    (by rw [sub_add_sub_cancel]; exact h.ux)
    (by rw [sub_add_sub_cancel]; exact h.wx)
  have hb := HexagonAlignment.ideal_triad h.bx h.zb h.yb
    (by rw [sub_sub_sub_cancel_right]; exact h.zy)
    (by rw [sub_add_sub_cancel]; exact h.zx)
    (by rw [sub_add_sub_cancel]; exact h.yx)
  apply (HexagonAlignment.ideal_alignment (by rw [sub_sub_sub_cancel_right]; exact h.ab) ha hb).mp
  unfold HexagonAlignment.spans
  rw [add_comm (A-X) (U-A), add_comm (B-X) (Z-B), add_comm (A-X) (W-A),
    add_comm (B-X) (Y-B), sub_add_sub_cancel, sub_add_sub_cancel,
    sub_add_sub_cancel, sub_add_sub_cancel, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    h.uz, h.wy]
  norm_num

private theorem translated_distal {a b c : V} (t : Tetra a b c)
    (pa : A = X+a) (pb : B = X+b) (pu : U = X+(a-c))
    (ha : ‖C-A‖^2 = 8/3) (hb : ‖C-B‖^2 = 8/3) (hu : ‖C-U‖^2 = 1) :
    ∃ i : Bool, C = X+distal a b c i := by
  rw [pa, ← sub_sub] at ha
  rw [pb, ← sub_sub] at hb
  rw [pu, ← sub_sub] at hu
  obtain ⟨i, hi⟩ := t.solve_distal ha hb hu
  exact ⟨i, by rw [← hi, add_sub_cancel]⟩

theorem Two.normal (h : Two X A B U C Z W D Y) :
    ∃ a b c : V, ∃ i j : Bool, Tetra a b c ∧
      A = X+a ∧ B = X+b ∧ U = X+(a-c) ∧ Z = X+(b-c) ∧ C = X+distal a b c i ∧
      W = X+(a-fourth a b c) ∧ Y = X+(b-fourth a b c) ∧ D = X+distal a b (fourth a b c) j := by
  obtain ⟨hu, hw, hs⟩ := h.align
  let a := A-X
  let b := B-X
  let c := A-U
  have hc : c = B-Z := by
    dsimp [c]
    rw [← neg_sub, hu, neg_sub]
  have ht : Tetra a b c := by
    apply Tetra.of_spans h.ax h.bx (by rw [norm_sub_rev]; exact h.ua)
    · rw [sub_sub_sub_cancel_right]; exact h.ab
    · dsimp [c]
      rw [sub_sub_sub_cancel_left]
      exact h.ux
    · rw [hc, sub_sub_sub_cancel_left]
      exact h.zx
  have hd : fourth a b c = A-W := by
    unfold fourth
    change -((A-X+(B-X))+(A-U)) = A-W
    rw [← hs]
    abel
  have pa : A = X+a := by dsimp [a]; abel
  have pb : B = X+b := by dsimp [b]; abel
  have pu : U = X+(a-c) := by dsimp [a,c]; abel
  have pz : Z = X+(b-c) := by rw [hc]; dsimp [b]; abel
  have pw : W = X+(a-fourth a b c) := by rw [hd]; dsimp [a]; abel
  have py : Y = X+(b-fourth a b c) := by
    rw [hd, ← neg_sub W, hw]
    dsimp [b]
    abel
  obtain ⟨i,pi⟩ := translated_distal ht pa pb pu h.ca h.cb h.cu
  obtain ⟨j,pj⟩ := translated_distal ht.fourth pa pb pw h.da h.db h.dw
  exact ⟨a,b,c,i,j,ht,pa,pb,pu,pz,pi,pw,py,pj⟩

assert_kernel_only Tetra.solve_distal
assert_kernel_only Two.align
assert_kernel_only Two.normal

end
end TetraStereo.Combinatorics.HexagonFrame

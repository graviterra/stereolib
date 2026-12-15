import TetraStereo.Combinatorics.HexagonStripTransfer

/-!
# Proper motions between strip frames

A frame consists of two consecutive rail steps and the transverse vector
from the other rail. Their Gram matrix is fixed. Equal signs of the oriented
volumes suffice to carry one frame to another by an orientation-preserving
linear isometry. We construct that isometry by determinant coordinates.
-/

namespace TetraStereo.Combinatorics.HexagonOrbit

open TetraStereo.Combinatorics.HexagonStrip
open scoped InnerProductSpace

noncomputable section

private theorem inner_formula (u v : V) :
    ⟪u,v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 2000000 in
theorem mixed_gram (u v t x y z : V) :
    det u v t * det x y z =
    ⟪u,x⟫_ℝ * (⟪v,y⟫_ℝ * ⟪t,z⟫_ℝ - ⟪v,z⟫_ℝ * ⟪t,y⟫_ℝ) -
    ⟪u,y⟫_ℝ * (⟪v,x⟫_ℝ * ⟪t,z⟫_ℝ - ⟪v,z⟫_ℝ * ⟪t,x⟫_ℝ) +
    ⟪u,z⟫_ℝ * (⟪v,x⟫_ℝ * ⟪t,y⟫_ℝ - ⟪v,y⟫_ℝ * ⟪t,x⟫_ℝ) := by
  simp only [det, inner_formula]
  ring

theorem same_of_sign {x y : ℝ} (hs : x^2 = y^2)
    (hb : decide (0 < x) = decide (0 < y)) : x = y := by
  have hh : 0 < x ↔ 0 < y := decide_eq_decide.mp hb
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
  · exact he
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have := hh.mpr (by linarith only [hx,he])
    linarith
  · linarith
  · have := hh.mp hx
    linarith

structure Frame where
  u : V
  v : V
  t : V
  uu : ‖u‖^2 = 1
  vv : ‖v‖^2 = 1
  tt : ‖t‖^2 = 8/3
  uv : ⟪u,v⟫_ℝ = 1/3
  ut : ⟪u,t⟫_ℝ = 0
  vt : ⟪v,t⟫_ℝ = 0

namespace Frame

def vol (f : Frame) := det f.u f.v f.t

theorem vol_sq (f : Frame) : f.vol^2 = 64/27 := by
  rw [vol, sq, mixed_gram]
  simp only [real_inner_self_eq_norm_sq, f.uu, f.vv, f.tt, f.uv, f.ut, f.vt,
    real_inner_comm f.u f.v, zero_mul]
  ring

theorem vol_ne (f : Frame) : f.vol ≠ 0 := by
  intro hz
  have h := f.vol_sq
  rw [hz] at h
  norm_num at h

def synth (f : Frame) (a b c : ℝ) : V := a • f.u + b • f.v + c • f.t

def decode (f g : Frame) (x : V) : V := g.synth
  (det x f.v f.t / f.vol) (det f.u x f.t / f.vol) (det f.u f.v x / f.vol)

set_option maxHeartbeats 1200000 in
theorem rebuild (f : Frame) (x : V) : f.decode f x = x := by
  have hc :
      det x f.v f.t • f.u + det f.u x f.t • f.v + det f.u f.v x • f.t =
        f.vol • x := by
    ext i
    fin_cases i <;> simp [det, vol] <;> ring
  calc
    _ = f.vol⁻¹ • (det x f.v f.t • f.u + det f.u x f.t • f.v + det f.u f.v x • f.t) := by
      unfold decode synth
      simp only [div_eq_mul_inv]
      module
    _ = x := by rw [hc, inv_smul_smul₀ f.vol_ne]

theorem onto (f : Frame) (x : V) : ∃ a b c : ℝ, f.synth a b c = x :=
  ⟨_,_,_, f.rebuild x⟩

set_option maxHeartbeats 1200000 in
theorem decode_synth (f g : Frame) (a b c : ℝ) :
    f.decode g (f.synth a b c) = g.synth a b c := by
  have hx : det (f.synth a b c) f.v f.t = a * f.vol := by
    simp [det, synth, vol]
    ring
  have hy : det f.u (f.synth a b c) f.t = b * f.vol := by
    simp [det, synth, vol]
    ring
  have hz : det f.u f.v (f.synth a b c) = c * f.vol := by
    simp [det, synth, vol]
    ring
  rw [decode, hx, hy, hz, mul_div_cancel_right₀ _ f.vol_ne,
    mul_div_cancel_right₀ _ f.vol_ne, mul_div_cancel_right₀ _ f.vol_ne]

theorem dot_synth (f : Frame) (a b c d e g : ℝ) :
    ⟪f.synth a b c, f.synth d e g⟫_ℝ =
    a*d + b*e + c*g*(8/3) + (a*e + b*d)/3 := by
  simp only [synth, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, f.uu, f.vv, f.tt, f.uv, f.ut, f.vt,
    real_inner_comm f.u f.v, real_inner_comm f.u f.t, real_inner_comm f.v f.t]
  ring

theorem dot (f g : Frame) (x y : V) :
    ⟪f.decode g x, f.decode g y⟫_ℝ = ⟪x,y⟫_ℝ := by
  obtain ⟨a,b,c,rfl⟩ := f.onto x
  obtain ⟨d,e,k,rfl⟩ := f.onto y
  rw [decode_synth, decode_synth, dot_synth, dot_synth]

def rotate (f g : Frame) : V ≃ₗᵢ[ℝ] V where
  toFun := f.decode g
  invFun := g.decode f
  left_inv x := by
    obtain ⟨a,b,c,rfl⟩ := f.onto x
    rw [decode_synth, decode_synth]
  right_inv x := by
    obtain ⟨a,b,c,rfl⟩ := g.onto x
    rw [decode_synth, decode_synth]
  map_add' x y := by
    obtain ⟨a,b,c,rfl⟩ := f.onto x
    obtain ⟨d,e,k,rfl⟩ := f.onto y
    have h (fr : Frame) : fr.synth a b c + fr.synth d e k = fr.synth (a+d) (b+e) (c+k) := by
      unfold synth; module
    rw [h, decode_synth, decode_synth, decode_synth, h]
  map_smul' s x := by
    obtain ⟨a,b,c,rfl⟩ := f.onto x
    have h (fr : Frame) : s • fr.synth a b c = fr.synth (s*a) (s*b) (s*c) := by
      unfold synth; module
    change _ = s • f.decode g (f.synth a b c)
    rw [h, decode_synth, decode_synth, h]
  norm_map' x := by
    have h := f.dot g x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem rotate_u (f g : Frame) : f.rotate g f.u = g.u := by
  simpa [synth] using f.decode_synth g 1 0 0

theorem rotate_v (f g : Frame) : f.rotate g f.v = g.v := by
  simpa [synth] using f.decode_synth g 0 1 0

theorem rotate_t (f g : Frame) : f.rotate g f.t = g.t := by
  simpa [synth] using f.decode_synth g 0 0 1

theorem proper (f g : Frame) (hs : decide (0 < f.vol) = decide (0 < g.vol)) (x y z : V) :
    det (f.rotate g x) (f.rotate g y) (f.rotate g z) = det x y z := by
  have he := same_of_sign (f.vol_sq.trans g.vol_sq.symm) hs
  apply mul_left_cancel₀ f.vol_ne
  have h := mixed_gram (f.rotate g f.u) (f.rotate g f.v) (f.rotate g f.t)
    (f.rotate g x) (f.rotate g y) (f.rotate g z)
  simp only [LinearIsometryEquiv.inner_map_map] at h
  rw [rotate_u, rotate_v, rotate_t] at h
  rw [he, vol, h, ← mixed_gram]
  exact congrArg (fun c => c * det x y z) he

end Frame

assert_kernel_only Frame.proper

end

end TetraStereo.Combinatorics.HexagonOrbit

import TetraStereo.Combinatorics.HexagonOrbitFrame
import TetraStereo.Combinatorics.HexagonNormal

/-!
# Orthogonal midpoint and half-diagonal spaces of a six-cycle

The even vertices are mᵢ+uᵢ and their opposite odd vertices mᵢ−uᵢ.
All even-to-even and odd-to-odd pairs are two edges apart. Every
even-to-odd pair except an opposite pair is a ring edge. Thus the
twelve equations here impose no restriction on the three opposite
distances.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def Frame (q : ℝ) (m u : Fin 3 → V) : Prop :=
  ∀ i j, i ≠ j →
    ‖(m i + u i) - (m j + u j)‖^2 = q ∧
    ‖(m i - u i) - (m j - u j)‖^2 = q ∧
    ‖(m i + u i) - (m j - u j)‖^2 = 1

def d (u : Fin 3 → V) (i : Fin 3) : ℝ := 4*‖u i‖^2

variable {q : ℝ} {m u : Fin 3 → V}

theorem opposite (m u : Fin 3 → V) (i : Fin 3) :
    ‖(m i + u i) - (m i - u i)‖^2 = d u i := by
  rw [show (m i + u i) - (m i - u i) = (2:ℝ) • u i by module,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,d]
  ring

private theorem pair {p r s : V}
    (e : ‖p + (r-s)‖^2 = q) (f : ‖p - (r-s)‖^2 = q)
    (g : ‖p + (r+s)‖^2 = 1) (h : ‖p - (r+s)‖^2 = 1) :
    ⟪r,s⟫_ℝ = (1-q)/4 ∧ ⟪p,r⟫_ℝ = 0 ∧ ⟪p,s⟫_ℝ = 0 ∧
    4*‖p‖^2 = 2*(q+1)-4*‖r‖^2-4*‖s‖^2 := by
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_sub_right,inner_add_right] at e f g h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem Frame.data (h : Frame q m u) (i j : Fin 3) (ne : i ≠ j) :
    ⟪u i,u j⟫_ℝ = (1-q)/4 ∧ ⟪m i-m j,u i⟫_ℝ = 0 ∧ ⟪m i-m j,u j⟫_ℝ = 0 ∧
    4*‖m i-m j‖^2 = 2*(q+1)-4*‖u i‖^2-4*‖u j‖^2 := by
  obtain ⟨a,b,c⟩ := h i j ne
  have e := (h j i ne.symm).2.2
  rw [norm_sub_rev] at e
  apply pair
  · rwa [show (m i-m j) + (u i-u j) = (m i+u i)-(m j+u j) by module]
  · rwa [show (m i-m j) - (u i-u j) = (m i-u i)-(m j-u j) by module]
  · rwa [show (m i-m j) + (u i+u j) = (m i+u i)-(m j-u j) by module]
  · rwa [show (m i-m j) - (u i+u j) = (m i-u i)-(m j+u j) by module]

theorem Frame.dot (h : Frame q m u) (i j : Fin 3) (ne : i ≠ j) : ⟪u i,u j⟫_ℝ = (1-q)/4 :=
  (h.data i j ne).1

theorem Frame.dot_four (h : Frame q m u) (i j : Fin 3) (ne : i ≠ j) :
    4*⟪u i,u j⟫_ℝ = 1-q := by
  rw [h.dot i j ne]
  ring

theorem Frame.mid_sq (h : Frame q m u) (i j : Fin 3) (ne : i ≠ j) :
    4*‖m i-m j‖^2 = 2*(q+1)-d u i-d u j := by
  unfold d
  linarith only [(h.data i j ne).2.2.2]

theorem Frame.orth (h : Frame q m u) (i j k : Fin 3) : ⟪m i-m j,u k⟫_ℝ = 0 := by
  have same (l : Fin 3) : ⟪m l-m k,u k⟫_ℝ = 0 := by
    by_cases e : l = k
    · simp [e]
    exact (h.data l k e).2.2.1
  rw [show m i-m j = (m i-m k)-(m j-m k) by module,inner_sub_left,same,same,sub_zero]

theorem Frame.perpendicular (h : Frame q m u) (i j k : Fin 3) :
    ⟪u k,m i-m j⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]

theorem Frame.u_ne (h : Frame q m u) (lo : 1 < q) (i j : Fin 3) (ne : i ≠ j) : u i ≠ u j := by
  intro e
  have a := h.dot i j ne
  rw [e,real_inner_self_eq_norm_sq] at a
  linarith only [a,sq_nonneg ‖u j‖,lo]

theorem Frame.u_zero_ne (h : Frame q m u) (lo : 1 < q) : u 0 ≠ 0 := by
  intro e
  have a := h.dot 0 1 (by decide)
  rw [e,inner_zero_left] at a
  linarith only [a,lo]

theorem Frame.cross_zero (h : Frame q m u) (lo : 1 < q) (i j k : Fin 3) :
    cp (m i-m j) (m i-m k) = 0 := by
  let r := cp (m i-m j) (m i-m k)
  have orth (l : Fin 3) : cp (u l) r = 0 := by
    unfold r
    rw [triple_cp,h.perpendicular,h.perpendicular,zero_smul,zero_smul,sub_zero]
  have zero : cp (u 1-u 2) r = 0 := by rw [cp_sub,orth,orth,sub_zero]
  have s := triple_cp (u 0) (u 1-u 2) r
  rw [zero,inner_sub_right,h.dot 0 1 (by decide),h.dot 0 2 (by decide),
    sub_self,zero_smul,sub_zero] at s
  have z (v : V) : cp v 0 = 0 := by ext l; fin_cases l <;> simp [cp]
  rw [z] at s
  have g : ⟪u 0,r⟫_ℝ = 0 :=
    (smul_eq_zero.mp s.symm).resolve_right (sub_ne_zero.mpr (h.u_ne lo 1 2 (by decide)))
  have t := triple_cp (u 0) (u 0) r
  rw [orth,z,g,zero_smul,real_inner_self_eq_norm_sq,zero_sub] at t
  have a := neg_eq_zero.mp t.symm
  exact (smul_eq_zero.mp a).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr (h.u_zero_ne lo)))

assert_kernel_only opposite
assert_kernel_only Frame.data
assert_kernel_only Frame.dot
assert_kernel_only Frame.dot_four
assert_kernel_only Frame.mid_sq
assert_kernel_only Frame.orth
assert_kernel_only Frame.perpendicular
assert_kernel_only Frame.u_ne
assert_kernel_only Frame.u_zero_ne
assert_kernel_only Frame.cross_zero
end
end TetraStereo.Combinatorics.Universal.Noise.Hex

import TetraStereo.Combinatorics.HexagonOrbitFrame

/-!
# A diagonal frame for four points

Use the two diagonals and twice the vector between their midpoints.
Small edge variation controls two rows of the Gram matrix. In the
plane, solving those two rows expresses the third vector in diagonal
coordinates with both coefficients strictly between −1 and 1.
-/

namespace TetraStereo.Combinatorics.Universal.FlipPlane

open HexagonStrip
open scoped InnerProductSpace

variable {u v w : V}

private theorem numerator {U V p q r : ℝ}
    (hU : |p| + |q| < U) (hV : |p| + |r| < V) :
    |V*q-p*r| < U*V-p^2 := by
  have hpos : 0 < V := by linarith [abs_nonneg p,abs_nonneg r]
  apply (abs_sub _ _).trans_lt
  rw [abs_mul,abs_mul,abs_of_pos hpos]
  linarith only [mul_lt_mul_of_pos_right hU hpos,
    mul_le_mul_of_nonneg_left hV.le (abs_nonneg p),sq_abs p]

theorem coefficients (h : det u v w = 0)
    (hu : |⟪u,v⟫_ℝ| + |⟪u,w⟫_ℝ| < ‖u‖^2)
    (hv : |⟪u,v⟫_ℝ| + |⟪v,w⟫_ℝ| < ‖v‖^2) :
    ∃ a b : ℝ, |a| < 1 ∧ |b| < 1 ∧ w = a • u + b • v := by
  let g := ‖u‖^2 * ‖v‖^2 - ⟪u,v⟫_ℝ^2
  let x := ‖v‖^2 * ⟪u,w⟫_ℝ - ⟪u,v⟫_ℝ * ⟪v,w⟫_ℝ
  let y := ‖u‖^2 * ⟪v,w⟫_ℝ - ⟪u,v⟫_ℝ * ⟪u,w⟫_ℝ
  have hx : |x| < g := numerator hu hv
  have hy : |y| < g := by
    unfold g
    rw [mul_comm (‖u‖^2)]
    exact numerator hv hu
  have hg : 0 < g := (abs_nonneg _).trans_lt hx
  have e : g • w = x • u + y • v := by
    apply ext_inner_right ℝ
    intro z
    have hdet := HexagonOrbit.mixed_gram u v w u v z
    rw [h,zero_mul,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      real_inner_comm u v,real_inner_comm u w,real_inner_comm v w] at hdet
    simp only [inner_add_left,real_inner_smul_left,g,x,y]
    linarith only [hdet]
  refine ⟨x/g,y/g,?_,?_,?_⟩
  · rwa [abs_div,abs_of_pos hg,div_lt_one hg]
  · rwa [abs_div,abs_of_pos hg,div_lt_one hg]
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,← e,inv_smul_smul₀ hg.ne']

private theorem weighted_le {a x : ℝ} (ha : |a| < 1) : a*x ≤ |x| := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha.le

theorem offset_le {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (e : w = a • u + b • v) :
    ‖w‖^2 ≤ |⟪u,w⟫_ℝ| + |⟪v,w⟫_ℝ| := by
  rw [← real_inner_self_eq_norm_sq]
  calc
    ⟪w,w⟫_ℝ = ⟪a • u + b • v,w⟫_ℝ := congrArg (fun t => ⟪t,w⟫_ℝ) e
    _ ≤ _ := by
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
      exact add_le_add (weighted_le ha) (weighted_le hb)

theorem sum_abs {p q δ : ℝ} (h : |p+q| ≤ δ) (k : |p-q| ≤ δ) :
    |p| + |q| ≤ δ := by
  obtain ⟨a,b⟩ := abs_le.mp h
  obtain ⟨c,d⟩ := abs_le.mp k
  rcases abs_choice p with hp|hp <;> rcases abs_choice q with hq|hq <;>
    linarith only [hp,hq,a,b,c,d]

variable (A B C D : V)

set_option maxHeartbeats 800000 in
theorem diagonal_volume :
    det (A-C) (B-D) (A+C-(B+D)) = -2 * det (B-A) (C-A) (D-A) := by
  simp [det]
  ring

theorem diagonal_sum :
    ‖A-C‖^2 + ‖B-D‖^2 + ‖A+C-(B+D)‖^2 =
      ‖A-B‖^2 + ‖B-C‖^2 + ‖C-D‖^2 + ‖D-A‖^2 := by
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,inner_add_right,
    real_inner_comm A D,real_inner_comm B C]
  ring

theorem diagonal_dots :
    let p := ⟪A-C,B-D⟫_ℝ
    let q := ⟪A-C,A+C-(B+D)⟫_ℝ
    let r := ⟪B-D,A+C-(B+D)⟫_ℝ
    (p+q = ‖D-A‖^2 - ‖C-D‖^2) ∧
    (p-q = ‖B-C‖^2 - ‖A-B‖^2) ∧
    (p+r = ‖D-A‖^2 - ‖A-B‖^2) ∧
    (p-r = ‖B-C‖^2 - ‖C-D‖^2) ∧
    (q+r = ‖D-A‖^2 - ‖B-C‖^2) ∧
    (q-r = ‖A-B‖^2 - ‖C-D‖^2) := by
  simp only [norm_sub_sq_real,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm A B,real_inner_comm A C,real_inner_comm A D,
    real_inner_comm B C,real_inner_comm B D,real_inner_comm C D]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

assert_kernel_only coefficients
assert_kernel_only offset_le
assert_kernel_only diagonal_volume
assert_kernel_only diagonal_sum
assert_kernel_only diagonal_dots

end TetraStereo.Combinatorics.Universal.FlipPlane

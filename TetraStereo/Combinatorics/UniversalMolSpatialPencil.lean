import TetraStereo.Combinatorics.HexagonStrip

/-! # One scalar covers a full pencil of reflection planes

Reflections depend only on the line spanned by the normal. The two
coefficients 1−t² and t never vanish together, and their projective
ratio attains every direction in the plane. The zero normal acts as
the identity, including in the distance and involution laws.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def refl (a x : V) : V := x - (2 * ⟪a,x⟫_ℝ / ⟪a,a⟫_ℝ) • a

theorem refl_inner (a x y : V) : ⟪refl a x,refl a y⟫_ℝ = ⟪x,y⟫_ℝ := by
  by_cases ha : a = 0
  · simp [ha,refl]
  have nz := (real_inner_self_pos.mpr ha).ne'
  simp only [refl,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm a x]
  field_simp
  ring

theorem refl_dist (a x y : V) : ‖refl a x - refl a y‖^2 = ‖x-y‖^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq,refl_inner]

theorem refl_refl (a x : V) : refl a (refl a x) = x := by
  have eq : ⟪a,refl a x⟫_ℝ = -⟪a,x⟫_ℝ := by
    by_cases ha : a = 0
    · simp [ha]
    have nz := (real_inner_self_pos.mpr ha).ne'
    rw [refl,inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ nz]
    ring
  rw [refl,eq,refl,mul_neg,neg_div,neg_smul,sub_neg_eq_add,sub_add_cancel]

theorem refl_scale (a x : V) (r : ℝ) (hr : r ≠ 0) : refl (r • a) x = refl a x := by
  by_cases ha : a = 0
  · simp [ha]
  have nz := (real_inner_self_pos.mpr ha).ne'
  simp only [refl,real_inner_smul_left,real_inner_smul_right,smul_smul]
  congr 2
  field_simp

theorem refl_send (u d : V) (sq : ‖u‖^2 = ‖d‖^2) : refl (u-d) u = d := by
  by_cases same : u-d = 0
  · simp [refl,sub_eq_zero.mp same]
  have eq : 2 * ⟪u-d,u⟫_ℝ = ⟪u-d,u-d⟫_ℝ := by
    simp only [inner_sub_left,inner_sub_right,real_inner_comm u d,real_inner_self_eq_norm_sq,sq]
    ring
  rw [refl,eq,div_self (real_inner_self_pos.mpr same).ne',one_smul,sub_sub_cancel]

def pencil (a b : V) (t : ℝ) := (1-t^2) • a + t • b

theorem pencil_onto (a b : V) (u v : ℝ) (nz : u ≠ 0 ∨ v ≠ 0) :
    ∃ t r : ℝ, r ≠ 0 ∧ pencil a b t = r • (u • a + v • b) := by
  by_cases hv : v = 0
  · have hu := nz.resolve_right (not_not.mpr hv)
    exact ⟨0,u⁻¹,inv_ne_zero hu,by simp [pencil,hv,smul_smul,hu]⟩
  let t := (Real.sqrt (u^2+4*v^2)-u) / (2*v)
  have eq : 2*v*t + u = Real.sqrt (u^2+4*v^2) := by
    rw [show 2*v*t = Real.sqrt (u^2+4*v^2)-u from
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hv),sub_add_cancel]
  have sq : (2*v*t+u)^2 = u^2+4*v^2 := by rw [eq,Real.sq_sqrt (by positivity)]
  have root : v * (1-t^2) = t*u := by
    apply mul_left_cancel₀ (show 4*v ≠ 0 from mul_ne_zero (by norm_num) hv)
    linarith only [sq]
  have ht : t ≠ 0 := by intro z; simp [z,hv] at root
  refine ⟨t,t/v,div_ne_zero ht hv,?_⟩
  have coef : t/v*u = 1-t^2 := by rw [div_mul_eq_mul_div,div_eq_iff hv,mul_comm _ v,root]
  rw [pencil,smul_add,smul_smul,smul_smul,coef,div_mul_cancel₀ _ hv]

theorem pencil_ne (a b : V) (ind : LinearIndependent ℝ ![a,b]) (t : ℝ) :
    pencil a b t ≠ 0 := by
  intro h
  have van := Fintype.linearIndependent_iff.mp ind ![1-t^2,t]
    (by simpa [pencil,Fin.sum_univ_two] using h)
  have z : t = 0 := van 1
  have bad : 1-t^2 = 0 := van 0
  simp [z] at bad

theorem pencil_ne_of_ortho (a b : V) (ha : a ≠ 0) (hb : b ≠ 0)
    (orth : ⟪a,b⟫_ℝ = 0) (t : ℝ) : pencil a b t ≠ 0 := by
  apply pencil_ne a b _ t
  refine linearIndependent_fin2.mpr ⟨hb,?_⟩
  intro r eq
  change r • b = a at eq
  apply (real_inner_self_pos.mpr ha).ne'
  calc
    _ = ⟪a,r • b⟫_ℝ := by rw [eq]
    _ = 0 := by rw [real_inner_smul_right,orth,mul_zero]

assert_kernel_only refl_inner
assert_kernel_only refl_dist
assert_kernel_only refl_refl
assert_kernel_only refl_scale
assert_kernel_only refl_send
assert_kernel_only pencil_onto
assert_kernel_only pencil_ne
assert_kernel_only pencil_ne_of_ortho

end
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge

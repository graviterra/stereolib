import TetraStereo.Combinatorics.UniversalMolIdealThree

/-!
# Three sharp axial tests and the integer triangle obstruction
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
open HexagonStrip
open scoped InnerProductSpace
variable {s d : ℝ} {i j k : ℕ} {a b c x y z : V}

def Bound (s d : ℝ) (i j k : ℕ) : Prop :=
  |(2*s+d)*(2*(i:ℝ)-j-k)| ≤ 3*d*((j:ℝ)+k)

def Windows (s d : ℝ) (i j k : ℕ) : Prop :=
  Bound s d i j k ∧ Bound s d j k i ∧ Bound s d k i j

theorem project (hd : 0 < d) (ab : Turn a b) (hy : DiskTest d b j y) :
    |⟪a,y⟫_ℝ| ≤ 3*d*j/4 := by
  have sq : 4*⟪y,y⟫_ℝ ≤ 3*(j:ℝ)^2*d^2 := by
    unfold DiskTest at hy
    by_cases e : j = 1
    · subst j
      have z : 4*⟪y,y⟫_ℝ = 3*d^2 := by simpa using hy.2
      simpa using z.le
    simpa [e] using hy.2
  have cs := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm ((2:ℝ) • a + b) y) 2
  have m : ‖(2:ℝ) • a + b‖^2 = 3 := by
    rw [norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      ← real_inner_self_eq_norm_sq a,← real_inner_self_eq_norm_sq b,real_inner_smul_left,
      ab.1,ab.2.1,ab.2.2]
    norm_num
  rw [mul_pow,m,← real_inner_self_eq_norm_sq y,sq_abs,inner_add_left,
    real_inner_smul_left,hy.1] at cs
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  linarith only [cs,sq]

theorem bound (hd : 0 < d) (h : Balance s d i j k) : Bound s d i j k := by
  obtain ⟨a,b,c,x,y,z,ab,bc,ca,hx,hy,hz,h⟩ := h
  have t := congrArg (fun v => ⟪a,v⟫_ℝ) h
  simp only [advance,inner_add_right,real_inner_smul_right,show ⟪a,a⟫_ℝ = 1 from ab.1,
    ab.2.2,ca.symm.2.2,
    hx.1,inner_zero_right] at t
  obtain ⟨yl,yr⟩ := abs_le.mp (project hd ab hy)
  obtain ⟨zl,zr⟩ := abs_le.mp (project hd ca.symm hz)
  unfold Bound
  apply abs_le.mpr
  constructor <;> linarith only [t,yl,yr,zl,zr]

theorem windows (hd : 0 < d) (h : Balance s d i j k) : Windows s d i j k :=
  ⟨bound hd h,bound hd (rotate h),bound hd (rotate (rotate h))⟩

theorem strict (hd : 0 < d) (hs : d < s) (hi : 0 < i) (h : Bound s d i j k) :
    i < j+k := by
  have p := (abs_le.mp h).2
  by_contra! ne
  have u : (j:ℝ)+k ≤ (i:ℝ) := by exact_mod_cast ne
  have v : (0:ℝ) < i := by exact_mod_cast hi
  have m := mul_pos (show 0 < 2*s+d-3*d by linarith) v
  linarith only [p,m,mul_le_mul_of_nonneg_left u (show 0 ≤ 2*s+d by linarith),
    mul_le_mul_of_nonneg_left u (show 0 ≤ 3*d by linarith)]

theorem equal_legs (hd : 0 < d) (hs : d < s) (h : Balance s d 1 j k) :
    j = k := by
  obtain ⟨_,p,q⟩ := windows hd h
  have hj : j = 0 ∨ j < k + 1 := or_iff_not_imp_left.mpr fun hn =>
    strict hd hs (by omega) p
  have hk : k = 0 ∨ k < 1 + j := or_iff_not_imp_left.mpr fun hn =>
    strict hd hs (by omega) q
  omega

assert_kernel_only project
assert_kernel_only windows
assert_kernel_only strict
assert_kernel_only equal_legs
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three

import TetraStereo.Combinatorics.UniversalMolIdealThreeBounds

/-!
# A single interval parameter suffices when the E runs are disks
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
open HexagonStrip
open scoped InnerProductSpace
variable {s d : ℝ} {i j k : ℕ} {a b c x y z : V}

private theorem helly {m n p r t u : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (a : |m-n| ≤ r+t) (b : |n-p| ≤ t+u) (c : |p-m| ≤ u+r) :
    ∃ q, |q+m| ≤ r ∧ |q+n| ≤ t ∧ |q+p| ≤ u := by
  obtain ⟨al,ar⟩ := abs_le.mp a
  obtain ⟨bl,br⟩ := abs_le.mp b
  obtain ⟨cl,cr⟩ := abs_le.mp c
  let q := max (-r-m) (max (-t-n) (-u-p))
  have l : -r-m ≤ q := le_max_left ..
  have v : max (-t-n) (-u-p) ≤ q := le_max_right ..
  obtain ⟨g,h⟩ := max_le_iff.mp v
  have upper : q ≤ r-m ∧ q ≤ t-n ∧ q ≤ u-p := by
    simp only [q,max_le_iff]
    exact ⟨⟨by linarith,by linarith,by linarith⟩,⟨by linarith,by linarith,by linarith⟩,
      by linarith,by linarith,by linarith⟩
  exact ⟨q,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

private theorem offset (h : Bound s d k i j) :
    |(2*s+d)*((k:ℝ)-j)-(2*s+d)*((i:ℝ)-k)| ≤ 3*d*i+3*d*j := by
  obtain ⟨l,r⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor <;> linarith only [l,r]

private theorem tangent {r : ℝ} (ab : Turn a b) (bc : Turn b c) (ca : Turn c a)
    (h : if i = 1 then |r| = 3*d else |r| ≤ 3*d*i) :
    DiskTest d a i ((r/6) • (b-c)) := by
  have sq : ⟪b-c,b-c⟫_ℝ = 3 := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,bc.1,bc.2.1,bc.2.2,bc.symm.2.2]
    norm_num
  refine ⟨by rw [real_inner_smul_right,inner_sub_right,ab.2.2,ca.symm.2.2,sub_self,mul_zero],?_⟩
  rw [real_inner_smul_left,real_inner_smul_right,sq]
  split at h <;> rename_i e
  · rw [if_pos e]
    have p : |r| ^ 2 = (3*d)^2 := congrArg (· ^ 2) h
    rw [sq_abs] at p
    linarith
  rw [if_neg e]
  have p := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at p
  linarith

private theorem planar (q : ℝ)
    (r : if i = 1 then |q+(2*s+d)*((k:ℝ)-j)| = 3*d else |q+(2*s+d)*((k:ℝ)-j)| ≤ 3*d*i)
    (t : if j = 1 then |q+(2*s+d)*((i:ℝ)-k)| = 3*d else |q+(2*s+d)*((i:ℝ)-k)| ≤ 3*d*j)
    (u : if k = 1 then |q+(2*s+d)*((j:ℝ)-i)| = 3*d else |q+(2*s+d)*((j:ℝ)-i)| ≤ 3*d*k) :
    Balance s d i j k := by
  obtain ⟨a,b,c,ab,bc,ca⟩ := axes
  refine ⟨_,_,_,_,_,_,ab,bc,ca,tangent ab bc ca r,tangent bc ca ab t,tangent ca ab bc u,?_⟩
  unfold advance
  rw [show a = -(b+c) from eq_neg_of_add_eq_zero_left (triangle ab bc ca)]
  module

theorem ones (s d : ℝ) (hd : 0 < d) : Balance s d 1 1 1 := by
  apply planar (3*d) <;> simp [abs_of_pos hd]

theorem disks (hd : 0 < d) (hi : i ≠ 1) (hj : j ≠ 1) (hk : k ≠ 1) :
    Balance s d i j k ↔ Windows s d i j k := by
  refine ⟨windows hd,?_⟩
  rintro ⟨r,t,u⟩
  obtain ⟨q,e,f,g⟩ := helly (r:=3*d*i) (t:=3*d*j) (u:=3*d*k)
    (by positivity) (by positivity) (by positivity)
    (offset u) (offset r) (offset t)
  exact planar q (by rw [if_neg hi]; exact e) (by rw [if_neg hj]; exact f)
    (by rw [if_neg hk]; exact g)

assert_kernel_only ones
assert_kernel_only disks
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three

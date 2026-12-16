import TetraStereo.Combinatorics.UniversalMolIdealThree

/-!
# Three turns with one short run and two equal long runs

For run lengths (1,k,k), closure asks the last two disks for a sum w
whose axial and transverse components are prescribed. Their difference
has a forced projection on the difference of the two axes. The least
total squared length occurs when this difference is parallel to that
axis difference. Choosing the one-step vector normal to the triangle
also equalizes the two lengths, so the lower bound is sufficient.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
open HexagonStrip
open scoped InnerProductSpace
open private common_normal from TetraStereo.Combinatorics.UniversalMolIdealDisk
noncomputable section

variable {s d X : ℝ} {k : ℕ} {a b c x y z : V}

private theorem offset (ab : Turn a b) (bc : Turn b c) (ca : Turn c a)
    (s d : ℝ) (k : ℕ) (x y z : V) :
    advance s d 1 a + advance s d k b + advance s d k c + x + y + z = 0 ↔
    y+z = (((k:ℝ)-1)*(s+d/2)) • a - x := by
  have h : b+c = -a := eq_neg_of_add_eq_zero_right (triangle ab bc ca)
  have e : advance s d 1 a + advance s d k b + advance s d k c =
      -(((k:ℝ)-1)*(s+d/2)) • a := by
    unfold advance
    rw [Nat.cast_one,add_assoc,← smul_add,h]
    module
  rw [e]
  constructor
  · intro q
    calc
      _ = (((k:ℝ)-1)*(s+d/2)) • a - x + (-(((k:ℝ)-1)*(s+d/2)) • a + x + y + z) := by
        rw [neg_smul]
        abel
      _ = _ := by rw [q,add_zero]
  intro q
  rw [add_assoc _ y z,q,neg_smul]
  abel

private theorem diff_sq (bc : Turn b c) : ⟪b-c,b-c⟫_ℝ = 3 := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,bc.1,bc.2.1,bc.2.2,bc.symm.2.2]
  norm_num

private theorem sum_sq (ha : UnitDir a) (ax : ⟪a,x⟫_ℝ = 0) (X : ℝ) :
    ⟪X • a-x,X • a-x⟫_ℝ = X^2 + ⟪x,x⟫_ℝ := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,ha,ax,real_inner_comm a x,ax]
  ring

private theorem cost (ab : Turn a b) (bc : Turn b c) (ca : Turn c a)
    (ax : ⟪a,x⟫_ℝ = 0) (by' : ⟪b,y⟫_ℝ = 0) (cz : ⟪c,z⟫_ℝ = 0)
    (sum : y+z = X • a - x) :
    4*X^2 + 3*⟪x,x⟫_ℝ ≤ 6*(⟪y,y⟫_ℝ+⟪z,z⟫_ℝ) := by
  have ayz : ⟪a,y+z⟫_ℝ = X := by
    rw [sum,inner_sub_right,real_inner_smul_right,ab.1,ax,mul_one,sub_zero]
  have proj : ⟪b-c,y-z⟫_ℝ = X := by
    rw [eq_neg_of_add_eq_zero_left (triangle ab bc ca),inner_neg_left,inner_add_left,
      inner_add_right,inner_add_right] at ayz
    rw [inner_sub_left,inner_sub_right,inner_sub_right]
    linarith only [ayz,by',cz]
  have low (u v : V) (u2 : ⟪u,u⟫_ℝ = 3) (uv : ⟪u,v⟫_ℝ = X) :
      X^2 ≤ 3*⟪v,v⟫_ℝ := by
    have q : 0 ≤ ⟪(3:ℝ) • v - X • u,(3:ℝ) • v - X • u⟫_ℝ := real_inner_self_nonneg
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm u v,uv,u2] at q
    linarith only [q]
  have p := low _ _ (diff_sq bc) proj
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at p
  have r : ⟪y+z,y+z⟫_ℝ = X^2 + ⟪x,x⟫_ℝ := by rw [sum,sum_sq ab.1 ax]
  rw [inner_add_left,inner_add_right,inner_add_right] at r
  linarith only [r,p]

private theorem normal (ab : Turn a b) (bc : Turn b c) (ca : Turn c a)
    (d : ℝ) : ∃ x : V, ⟪a,x⟫_ℝ = 0 ∧ ⟪b,x⟫_ℝ = 0 ∧ ⟪c,x⟫_ℝ = 0 ∧
    4*⟪x,x⟫_ℝ = 3*d^2 := by
  have ad : ⟪a,b-c⟫_ℝ = 0 := by rw [inner_sub_right,ab.2.2,ca.symm.2.2,sub_self]
  obtain ⟨q,n,aq,dq⟩ := common_normal ab.1 ad
  have e := congrArg (fun v => ⟪v,q⟫_ℝ) (triangle ab bc ca)
  dsimp only at e
  rw [inner_add_left,inner_add_left,inner_zero_left] at e
  rw [inner_sub_left] at dq
  have bq : ⟪b,q⟫_ℝ = 0 := by linarith
  have cq : ⟪c,q⟫_ℝ = 0 := by linarith
  refine ⟨(d*radius) • q,?_,?_,?_,?_⟩
  all_goals simp only [real_inner_smul_left,real_inner_smul_right,aq,bq,cq,mul_zero]
  rw [real_inner_self_eq_norm_sq,n]
  linarith only [congrArg (fun t => d^2*t) radius_sq]

private def half (X : ℝ) (a b c x : V) :=
  (1/2:ℝ) • (X • a - x + (X/3) • (b-c))

private theorem half_fit (ab : Turn a b) (bc : Turn b c) (ca : Turn c a)
    (ax : ⟪a,x⟫_ℝ = 0) (bx : ⟪b,x⟫_ℝ = 0) (cx : ⟪c,x⟫_ℝ = 0)
    (X : ℝ) :
    ⟪b,half X a b c x⟫_ℝ = 0 ∧
    12*⟪half X a b c x,half X a b c x⟫_ℝ = 4*X^2+3*⟪x,x⟫_ℝ := by
  constructor
  · rw [half,real_inner_smul_right,inner_add_right,inner_sub_right,
      real_inner_smul_right,real_inner_smul_right,inner_sub_right,bc.1,ab.symm.2.2,bc.2.2,bx]
    ring
  have ort : ⟪X • a-x,b-c⟫_ℝ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,inner_sub_right,ab.2.2,ca.symm.2.2,
      real_inner_comm (b-c) x,inner_sub_left,bx,cx]
    ring
  unfold half
  simp only [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    sum_sq ab.1 ax,diff_sq bc,real_inner_comm (X • a-x) (b-c),ort]
  ring

/-- A circle and two equal disks give an exact polynomial threshold. -/
theorem single {s d : ℝ} (_hd : 0<d) (k : ℕ) (hk : 2 ≤ k) :
    Balance s d 1 k k ↔
      4 * ((k:ℝ)-1)^2 * (2*s+d)^2 + 9*d^2 ≤ 36*(k:ℝ)^2*d^2 := by
  let X := ((k:ℝ)-1)*(s+d/2)
  have p : k ≠ 1 := by omega
  have compare : 4 * ((k:ℝ)-1)^2 * (2*s+d)^2 = 16*X^2 := by unfold X; ring
  rw [compare]
  constructor
  · rintro ⟨a,b,c,x,y,z,ab,bc,ca,hx,hy,hz,sum⟩
    simp only [DiskTest,if_true,if_neg p] at hx hy hz
    have w := (offset ab bc ca s d k x y z).mp sum
    have q := cost ab bc ca hx.1 hy.1 hz.1 w
    change 4*X^2 + _ ≤ _ at q
    linarith only [q,hx.2,hy.2,hz.2]
  intro fit
  obtain ⟨a,b,c,ab,bc,ca⟩ := axes
  obtain ⟨x,ax,bx,cx,size⟩ := normal ab bc ca d
  obtain ⟨by',y2⟩ := half_fit ab bc ca ax bx cx X
  obtain ⟨cz,z2⟩ := half_fit ca.symm bc.symm ab.symm ax cx bx X
  refine ⟨a,b,c,x,half X a b c x,half X a c b x,ab,bc,ca,
    ⟨ax,by simpa using size⟩,⟨by',?_⟩,⟨cz,?_⟩,(offset ab bc ca ..).mpr ?_⟩
  · rw [if_neg p]
    linarith only [fit,size,y2]
  · rw [if_neg p]
    linarith only [fit,size,z2]
  unfold half X
  module

assert_kernel_only single
end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three

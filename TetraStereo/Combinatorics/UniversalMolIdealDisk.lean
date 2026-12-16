import TetraStereo.Combinatorics.UniversalMolIdealWalk
import TetraStereo.Combinatorics.UniversalHingeCircleFrame

/-!
# Exact displacement of an arbitrary consecutive E run

An E site propagates its incoming single-bond direction unchanged.
After subtracting the advance along that direction, its independent
double-bond contribution can point anywhere on a transverse circle.
Two circles already fill their entire sum disk, including the origin.
This eliminates all internal axes of the run for endpoint constraints.
It does not eliminate checks on intermediate positions or contacts.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def radius : ℝ := Real.sqrt 3 / 2

theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem radius_sq : radius^2 = 3/4 := by
  rw [radius,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

/-- Before multiplication by the physical double-bond length. -/
def Locus (u : V) (k : ℕ) (w : V) : Prop :=
  ⟪u,w⟫_ℝ = 0 ∧ if k = 1 then ‖w‖ = radius else ‖w‖ ≤ (k:ℝ)*radius

variable {u t w x y : V} {k : ℕ} {s d : ℝ}

theorem locus_zero (u w : V) : Locus u 0 w ↔ w = 0 := by
  simp [Locus]
  rintro rfl
  exact inner_zero_right _

theorem locus_one (u w : V) : Locus u 1 w ↔ ⟪u,w⟫_ℝ = 0 ∧ ‖w‖ = radius := by
  simp [Locus]

theorem locus_disk (hk : 2 ≤ k) (u w : V) :
    Locus u k w ↔ ⟪u,w⟫_ℝ = 0 ∧ ‖w‖ ≤ (k:ℝ)*radius := by
  simp [Locus,show k ≠ 1 by omega]

theorem Locus.bound (h : Locus u k w) : ‖w‖ ≤ (k:ℝ)*radius := by
  rcases h with ⟨_,r⟩
  split at r
  · rename_i e
    simp [r,e]
  exact r

private theorem circle_in (hk : 1 ≤ k) (h : Locus u 1 w) : Locus u k w := by
  rcases hk.eq_or_lt with e|e
  · exact e ▸ h
  rw [locus_disk e]
  rw [locus_one] at h
  refine ⟨h.1,?_⟩
  rw [h.2]
  exact le_mul_of_one_le_left radius_pos.le (by exact_mod_cast hk)

private theorem common_normal (hu : UnitDir u) (h : ⟪u,w⟫_ℝ = 0) :
    ∃ q : V, ‖q‖ = 1 ∧ ⟪u,q⟫_ℝ = 0 ∧ ⟪w,q⟫_ℝ = 0 := by
  have nz : u ≠ 0 := by rintro rfl; simp [UnitDir] at hu
  by_cases z : w = 0
  · obtain ⟨f⟩ := Universal.Hinge.circleFrame_exists u nz
    exact ⟨f.u,f.u_unit,f.du,by rw [z,inner_zero_left]⟩
  obtain ⟨f,orth,_⟩ := Universal.Hinge.circleFrame_aligned u w nz z (by rw [real_inner_comm,h])
  exact ⟨f.u,f.u_unit,f.du,orth⟩

/-- Lift a point of the two-step disk by reflecting two circle vectors
about their midpoint. The midpoint may be zero. -/
theorem split_two (hu : UnitDir u) (h : ⟪u,w⟫_ℝ = 0) (small : ‖w‖ ≤ 2*radius) :
    ∃ x y, Locus u 1 x ∧ Locus u 1 y ∧ w = x+y := by
  obtain ⟨q,hq,uq,wq⟩ := common_normal hu h
  let m := (1/2:ℝ) • w
  let a := Real.sqrt (radius^2 - ‖m‖^2)
  let v := a • q
  have bound : ‖m‖ ≤ radius := by
    rw [show m = (1/2:ℝ) • w from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith
  have orth : ⟪m,v⟫_ℝ = 0 := by simp [m,v,real_inner_smul_left,real_inner_smul_right,wq]
  have size : ‖v‖^2 = radius^2 - ‖m‖^2 := by
    rw [show v = a • q from rfl,norm_smul,hq,mul_one,Real.norm_eq_abs,sq_abs]
    exact Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) bound 2))
  have um : ⟪u,m⟫_ℝ = 0 := by simp [m,real_inner_smul_right,h]
  have uv : ⟪u,v⟫_ℝ = 0 := by simp [v,real_inner_smul_right,uq]
  refine ⟨m+v,m-v,(locus_one ..).mpr ⟨by rw [inner_add_right,um,uv,add_zero],?_⟩,
    (locus_one ..).mpr ⟨by rw [inner_sub_right,um,uv,sub_zero],?_⟩,?_⟩
  · have z := norm_add_sq_real m v
    nlinarith only [z,orth,size,norm_nonneg (m+v),radius_pos]
  · have z := norm_sub_sq_real m v
    nlinarith only [z,orth,size,norm_nonneg (m-v),radius_pos]
  unfold m
  module

/-- Exact recurrence for the transverse contributions. For a long
target take the first radius along the target and recurse on the residual.
For a short target the two-vector construction already fits. -/
theorem locus_succ (hu : UnitDir u) (k : ℕ) (w : V) :
    Locus u (k+1) w ↔ ∃ x y, Locus u 1 x ∧ Locus u k y ∧ w = x+y := by
  by_cases zero : k = 0
  · subst k
    simp [locus_zero]
  rw [locus_disk (by omega : 2 ≤ k+1),Nat.cast_add,Nat.cast_one]
  constructor
  · rintro ⟨h,dist⟩
    by_cases short : ‖w‖ ≤ 2*radius
    · obtain ⟨x,y,hx,hy,e⟩ := split_two hu h short
      exact ⟨x,y,hx,circle_in (by omega) hy,e⟩
    have big : 2*radius < ‖w‖ := lt_of_not_ge short
    have hk : 2 ≤ k := by
      by_contra! bad
      have z : k = 1 := by omega
      rw [z,Nat.cast_one] at dist
      linarith
    have pos : 0 < ‖w‖ := by linarith [radius_pos]
    let t := radius/‖w‖
    have tp : 0 < t := div_pos radius_pos pos
    have tq : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one pos).mpr (by linarith [radius_pos]))
    have norm : t*‖w‖ = radius := div_mul_cancel₀ _ pos.ne'
    refine ⟨t • w,(1-t) • w,(locus_one ..).mpr ⟨?_,?_⟩,
      (locus_disk hk ..).mpr ⟨?_,?_⟩,?_⟩
    · rw [real_inner_smul_right,h,mul_zero]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp,norm]
    · rw [real_inner_smul_right,h,mul_zero]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg tq]
      linarith
    module
  rintro ⟨x,y,hx,hy,rfl⟩
  refine ⟨by rw [inner_add_right,hx.1,hy.1,add_zero],?_⟩
  have a := (locus_one ..).mp hx
  linarith only [norm_add_le x y,a.2,hy.bound]

/-- The transverse part of one double bond is freely chosen on a circle. -/
theorem frame_circle (hu : UnitDir u) (t : V) :
    Frame .E u t u ↔ Locus u 1 (t - (1/2:ℝ) • u) := by
  rw [frameE,locus_one]
  have sq : ‖t - (1/2:ℝ) • u‖^2 = ⟪t,t⟫_ℝ + 1/4 - ⟪u,t⟫_ℝ := by
    rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq t,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs,← real_inner_self_eq_norm_sq u,hu,real_inner_smul_right,
      real_inner_comm u t]
    ring
  rw [inner_sub_right,real_inner_smul_right,hu]
  constructor
  · rintro ⟨_,ht,dot,_⟩
    unfold UnitDir at ht
    refine ⟨by linarith,?_⟩
    nlinarith only [radius_sq,radius_pos,sq,ht,dot,norm_nonneg (t - (1/2:ℝ) • u)]
  rintro ⟨orth,norm⟩
  rw [norm,radius_sq] at sq
  exact ⟨hu,by unfold UnitDir; linarith,by linarith,rfl⟩

/-- The actual center of the translated disk, including the single
bond at the beginning of every step. -/
def advance (s d : ℝ) (k : ℕ) (u : V) : V := ((k:ℝ)*(s+d/2)) • u

private theorem advance_succ (s d : ℝ) (k : ℕ) (u t z : V) :
    step s d u t + (advance s d k u + d • z) =
      advance s d (k+1) u + d • (t - (1/2:ℝ) • u + z) := by
  unfold step advance
  rw [Nat.cast_succ]
  module

/-- No intermediate double-bond axes appear on the right. The zero-step
walk accepts any starting vector. Every positive run forces a unit input. -/
theorem walk_E (s d : ℝ) (k : ℕ) (u v r : V) :
    Walk s d (List.replicate k .E) u v r ↔ v = u ∧ (k = 0 ∨ UnitDir u) ∧
      ∃ w, Locus u k w ∧ r = advance s d k u + d • w := by
  induction k generalizing v r with
  | zero => simp [walk_nil,locus_zero,advance,eq_comm]
  | succ k ih =>
    rw [List.replicate_succ,walk_cons]
    constructor
    · rintro ⟨t,a,b,h,p,e⟩
      obtain ⟨hu,_,_,same⟩ := (frameE ..).mp h
      subst a
      obtain ⟨out,_,z,hz,disp⟩ := (ih v b).mp p
      refine ⟨out,.inr hu,t-(1/2:ℝ) • u + z,?_,?_⟩
      · exact (locus_succ hu k _).mpr ⟨_,_,(frame_circle hu t).mp h,hz,rfl⟩
      rw [e,disp,advance_succ]
    rintro ⟨out,dom,w,hw,e⟩
    have hu := dom.resolve_left (Nat.succ_ne_zero _)
    obtain ⟨x,y,hx,hy,xy⟩ := (locus_succ hu k w).mp hw
    let t := x + (1/2:ℝ) • u
    have ht : t - (1/2:ℝ) • u = x := add_sub_cancel_right ..
    refine ⟨t,u,advance s d k u + d • y,
      (frame_circle hu t).mpr (by rw [ht]; exact hx),
      (ih ..).mpr ⟨out,.inr hu,y,hy,rfl⟩,?_⟩
    rw [advance_succ,ht,e,xy]

/-- Divide out the positive double-bond length to obtain the unscaled
circle or disk test on the observed endpoint displacement. -/
theorem disk_iff (s d : ℝ) (hd : 0 < d) (k : ℕ) (u v r : V) :
    Walk s d (List.replicate k .E) u v r ↔ v = u ∧ (k = 0 ∨ UnitDir u) ∧
      Locus u k (d⁻¹ • (r - advance s d k u)) := by
  rw [walk_E]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨w,h,e⟩
    rw [e,add_sub_cancel_left,inv_smul_smul₀ hd.ne']
    exact h
  intro h
  exact ⟨_,h,by rw [smul_inv_smul₀ hd.ne',add_sub_cancel]⟩

/-- The same endpoint test in polynomial form. All coefficients are
rational. No auxiliary axis, square root, or division by a bond length
is needed to impose the condition on a larger system. -/
def DiskTest (d : ℝ) (u : V) (k : ℕ) (z : V) : Prop :=
  ⟪u,z⟫_ℝ = 0 ∧ if k = 1 then 4*⟪z,z⟫_ℝ = 3*d^2
    else 4*⟪z,z⟫_ℝ ≤ 3*(k:ℝ)^2*d^2

theorem disk_polynomial (s d : ℝ) (hd : 0 < d) (k : ℕ) (u v r : V) :
    Walk s d (List.replicate k .E) u v r ↔ v = u ∧ (k = 0 ∨ UnitDir u) ∧
      DiskTest d u k (r - advance s d k u) := by
  rw [disk_iff s d hd]
  generalize r - advance s d k u = z
  unfold Locus DiskTest
  rw [real_inner_smul_right,inv_mul_eq_iff_eq_mul₀ hd.ne',mul_zero,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),real_inner_self_eq_norm_sq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  split
  · rw [inv_mul_eq_iff_eq_mul₀ hd.ne',
      ← sq_eq_sq₀ (norm_nonneg z) (mul_pos hd radius_pos).le,mul_pow,radius_sq]
    constructor <;> intro h <;> linarith
  rw [inv_mul_le_iff₀ hd,← sq_le_sq₀ (norm_nonneg z)
    (mul_nonneg hd.le (mul_nonneg (Nat.cast_nonneg _) radius_pos.le)),
    mul_pow,mul_pow,radius_sq]
  constructor <;> intro h <;> linarith

assert_kernel_only radius_pos
assert_kernel_only radius_sq
assert_kernel_only locus_zero
assert_kernel_only locus_one
assert_kernel_only locus_disk
assert_kernel_only Locus.bound
assert_kernel_only split_two
assert_kernel_only locus_succ
assert_kernel_only frame_circle
assert_kernel_only walk_E
assert_kernel_only disk_iff
assert_kernel_only disk_polynomial
end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal

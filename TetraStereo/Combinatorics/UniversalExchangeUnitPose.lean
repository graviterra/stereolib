import TetraStereo.Combinatorics.UniversalExchangeBandsMotion

/-!
# Fixed backbone geometry and unit normal pendants

Place an uncolored cycle on a regular polygon. Every leaf is exactly
one unit above or below its vertex. The choice of side affects neither
the backbone distances nor the pendant lengths or their right angles
to the plane. Volumes use a cyclically ordered triple of ring vertices.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing
open UniversalStereo HexagonStrip
open scoped InnerProductSpace

variable {n : ℕ} [NeZero n] {d : ℕ}

def height (d : ℕ) (i : Site n) : ℝ :=
  if i.2 then if d ∣ i.1.val then 1 else -1 else 0

noncomputable def pose (d : ℕ) (u : Circle) (v : XYZ (Site n)) : ℝ :=
  let w : ℂ := (u * ZMod.toCircle v.1.1 : Circle)
  ![w.re,w.im,height d v.1] v.2

theorem pos_at (d : ℕ) (u : Circle) (i : Site n) (k : Fin 3) :
    decode (pose d u) i k = ![((u * ZMod.toCircle i.1 : Circle) : ℂ).re,
      ((u * ZMod.toCircle i.1 : Circle) : ℂ).im,height d i] k := rfl

theorem distinct (d : ℕ) (u : Circle) :
    Function.Injective (decode (pose (n := n) d u)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  have f : (u * ZMod.toCircle i : Circle) = u * ZMod.toCircle j := by
    apply Subtype.ext
    exact Complex.ext (congrArg (fun v => v.ofLp 0) e) (congrArg (fun v => v.ofLp 1) e)
  have ij := ZMod.injective_toCircle (mul_left_cancel f)
  subst j
  have h : height d (i,b) = height d (i,c) := congrArg (fun v => v.ofLp 2) e
  cases b <;> cases c <;> simp [height] at h ⊢ <;> split at h <;> norm_num at h

theorem pose_cont (n d : ℕ) [NeZero n] : Continuous (pose (n := n) d) := by
  apply continuous_pi
  rintro ⟨i,k⟩
  have c : Continuous (fun u : Circle => ((u * ZMod.toCircle i.1 : Circle) : ℂ)) :=
    continuous_subtype_val.comp (continuous_id.mul continuous_const)
  fin_cases k
  · exact Complex.continuous_re.comp c
  · exact Complex.continuous_im.comp c
  exact continuous_const

theorem rotate_eq (hd : d ∣ n) {k : ℕ} (hk : d ∣ k) :
    act (step n ^ k) (pose d 1) = pose d (ZMod.toCircle (-(k : ZMod n))) := by
  rw [step_pow]
  funext v
  change decode (act (shift (k : ZMod n)) (pose d 1)) v.1 v.2 =
    decode (pose d (ZMod.toCircle (-(k : ZMod n)))) v.1 v.2
  rw [decoded,pos_at,pos_at]
  have bij : d ∣ (v.1.1 - (k : ZMod n)).val ↔ d ∣ v.1.1.val := by
    rw [residue hd,residue hd,map_sub,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hk,sub_zero]
  simp only [height,bij,one_mul]
  simp only [sub_eq_add_neg,add_comm v.1.1,AddChar.map_add_eq_mul]

noncomputable def chordSq (i : ZMod n) : ℝ := Complex.normSq (1 - (ZMod.toCircle i : ℂ))

private theorem distance_circle (u : Circle) (i j : ZMod n) :
    Complex.normSq (((u * ZMod.toCircle i : Circle) : ℂ) -
      ((u * ZMod.toCircle j : Circle) : ℂ)) = chordSq (j-i) := by
  have e : ((u * ZMod.toCircle i : Circle) : ℂ) - ((u * ZMod.toCircle j : Circle) : ℂ) =
      ((u * ZMod.toCircle i : Circle) : ℂ) * (1 - (ZMod.toCircle (j-i) : ℂ)) := by
    rw [mul_sub,mul_one,← Circle.coe_mul,mul_assoc,← AddChar.map_add_eq_mul,add_sub_cancel]
  rw [e,Complex.normSq_mul,Circle.normSq_coe,one_mul,chordSq]

theorem all_sq (d : ℕ) (u : Circle) (i j : Site n) :
    ‖decode (pose d u) i - decode (pose d u) j‖^2 =
      chordSq (j.1-i.1) + (height d i - height d j)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,← distance_circle u,Complex.normSq_apply]
  simp [Fin.sum_univ_succ,pos_at]
  ring

theorem backbone (d : ℕ) (u : Circle) (i j : ZMod n) :
    ‖decode (pose d u) (i,false) - decode (pose d u) (j,false)‖^2 = chordSq (j-i) := by
  rw [all_sq]
  simp [height]

theorem backbone_same (d e : ℕ) (u v : Circle) (i j t : ZMod n) :
    ‖decode (pose d u) (i+t,false) - decode (pose d u) (j+t,false)‖^2 =
      ‖decode (pose e v) (i,false) - decode (pose e v) (j,false)‖^2 := by
  rw [backbone,backbone,add_sub_add_right_eq_sub]

theorem pythagorean (d : ℕ) (u : Circle) (i j : ZMod n) :
    ‖decode (pose d u) (i,true) - decode (pose d u) (j,false)‖^2 =
      ‖decode (pose d u) (i,false) - decode (pose d u) (j,false)‖^2 + 1 := by
  rw [all_sq,backbone]
  by_cases h : d ∣ i.val <;> simp [height,h]

theorem pendant (d : ℕ) (u : Circle) (i : ZMod n) : (rod i).eval (pose d u) = 1 := by
  rw [rod,eval_pairSquare,all_sq]
  by_cases h : d ∣ i.val <;> simp [h,height,chordSq]

theorem perpendicular (d : ℕ) (u : Circle) (i j k : ZMod n) :
    ⟪decode (pose d u) (i,true) - decode (pose d u) (i,false),
      decode (pose d u) (j,false) - decode (pose d u) (k,false)⟫_ℝ = 0 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,pos_at,height]

noncomputable def vol (i : ZMod n) (x : XYZ (Site n) → ℝ) :=
  volumeAt (i,false) (decode x) (i+1,false) (i+2,false) (i,true)

private theorem area_formula (a z : ℂ) :
    ((a*z).re-a.re) * ((a*(z*z)).im-a.im) - ((a*z).im-a.im) * ((a*(z*z)).re-a.re) =
      Complex.normSq a * Complex.normSq (1-z) * z.im := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,Complex.mul_re,Complex.mul_im]
  ring

/-- The first step of a regular n-gon is nonreal for n ≥ 3.
Otherwise its square would be the identity. -/
theorem step_nonreal (hn : 3 ≤ n) : ((ZMod.toCircle (1 : ZMod n)) : ℂ).im ≠ 0 := by
  let z := ZMod.toCircle (1 : ZMod n)
  intro h
  change (z : ℂ).im = 0 at h
  have a := Circle.normSq_coe z
  rw [Complex.normSq_apply,h,mul_zero,add_zero] at a
  have e : z * z = 1 := by
    apply Circle.coe_eq_one.mp
    rw [Circle.coe_mul]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,h,a]
  have sq : ZMod.toCircle (2 : ZMod n) = ZMod.toCircle (0:ZMod n) := by
    rw [show (2:ZMod n) = 1+1 by norm_num,AddChar.map_add_eq_mul]
    simpa only [AddChar.map_zero_eq_one] using e
  have dvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by
    simpa only [Nat.cast_ofNat] using ZMod.injective_toCircle sq)
  exact (by omega : ¬ n ≤ 2) (Nat.le_of_dvd (by decide) dvd)

theorem vol_eq (d : ℕ) (u : Circle) (i : ZMod n) :
    vol i (pose d u) =
      chordSq (1:ZMod n) * (ZMod.toCircle (1:ZMod n) : ℂ).im * height d (i,true) := by
  let a := u * ZMod.toCircle i
  let z := ZMod.toCircle (1:ZMod n)
  have b : u * ZMod.toCircle (i+1) = a * z := by
    rw [AddChar.map_add_eq_mul,← mul_assoc]
  have c : u * ZMod.toCircle (i+2) = a * (z*z) := by
    rw [show (2:ZMod n) = 1+1 by norm_num,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,
      ← mul_assoc]
  have f (j : ZMod n) : height d (j,false) = 0 := rfl
  have area := area_formula (a:ℂ) (z:ℂ)
  rw [Circle.normSq_coe,one_mul] at area
  have x (j : Site n) : decode (pose d u) j 0 = ((u * ZMod.toCircle j.1 : Circle) : ℂ).re := rfl
  have y (j : Site n) : decode (pose d u) j 1 = ((u * ZMod.toCircle j.1 : Circle) : ℂ).im := rfl
  have t (j : Site n) : decode (pose d u) j 2 = height d j := rfl
  simp only [vol,volumeAt,det,PiLp.sub_apply,x,y,t,f,b,c]
  change _ = Complex.normSq (1-(z:ℂ)) * (z:ℂ).im * height d (i,true)
  rw [← area]
  unfold a
  simp only [Circle.coe_mul]
  ring

theorem vol_pose (hn : 3 ≤ n) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ d u (i : ZMod n), vol i (pose d u) = c * height d (i,true) := by
  have h := step_nonreal hn
  have e : (1:ℂ) ≠ ZMod.toCircle (1:ZMod n) := by
    intro eq
    rw [← eq,Complex.one_im] at h
    exact h rfl
  exact ⟨_,mul_ne_zero (Complex.normSq_pos.mpr (sub_ne_zero.mpr e)).ne' h,vol_eq⟩

assert_kernel_only distinct
assert_kernel_only pose_cont
assert_kernel_only rotate_eq
assert_kernel_only all_sq
assert_kernel_only backbone_same
assert_kernel_only pythagorean
assert_kernel_only pendant
assert_kernel_only perpendicular
assert_kernel_only step_nonreal
assert_kernel_only vol_eq
assert_kernel_only vol_pose

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing

import TetraStereo.Engine.RingStrychnineWindow

/-!
# When two strychnine geometry libraries can agree on one F-ring population

Only the two selected observations are considered. The short band is automatic
for every distribution by RingStrychnineWindow.automatic. We vary the symmetric
half-width on the longer distance about 3.596 Å. The same population must fit
both libraries. Each is free to mix its own geometries.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingStrychnineAgreement
open RingStrychnineWindow RingStrychnine
noncomputable section
set_option maxHeartbeats 2000000

def center : ℚ := 3596/1000
def L (e : ℚ) := 1000000 / (center+e)^6
def U (e : ℚ) := 1000000 / (center-e)^6

/-- Koos weights on k1,k3,k2. Only k2 has positive twist. -/
def K (e : ℚ) (p : ℝ) : Prop :=
  ∃ x y : ℝ, simplex x y 0 p 0 ∧ band diagnostic (L e) (U e) x y 0 p 0

/-- DFT weights on major and minor. Only minor has positive twist. -/
def S (e : ℚ) (p : ℝ) : Prop :=
  simplex 0 0 (1-p) 0 p ∧ band diagnostic (L e) (U e) 0 0 (1-p) 0 p

def agree (e : ℚ) : Prop := ∃ p, K e p ∧ S e p

theorem mono {e f : ℚ} (he : 0 ≤ e) (ef : e ≤ f) (hf : f < center)
    (h : agree e) : agree f := by
  have l : L f ≤ L e :=
    div_le_div_of_nonneg_left (by norm_num)
      (pow_pos (add_pos_of_pos_of_nonneg (by decide +kernel : 0 < center) he) 6)
      (pow_le_pow_left₀ (add_nonneg (by decide +kernel : 0 ≤ center) he)
        (add_le_add_right ef _) 6)
  have u : U e ≤ U f :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos (sub_pos.mpr hf) 6)
      (pow_le_pow_left₀ (sub_nonneg.mpr hf.le) (by linarith) 6)
  have lower : (L f : ℝ) ≤ L e := by exact_mod_cast l
  have upper : (U e : ℝ) ≤ U f := by exact_mod_cast u
  obtain ⟨p,⟨x,y,w,a,b⟩,z,c,d⟩ := h
  exact ⟨p,⟨x,y,w,lower.trans a,b.trans upper⟩,z,lower.trans c,d.trans upper⟩

def cut : ℚ := 22428/1000000
def below : ℚ := 65025/1000000
def above : ℚ := 65026/1000000

theorem split {e r : ℚ}
    (a : (1-r)*diagnostic k3 + r*diagnostic k2 < L e)
    (b : U e < (1-r)*diagnostic major + r*diagnostic minor) :
    (∀ p : ℝ, K e p → (r : ℝ) < p) ∧ (∀ p : ℝ, S e p → p < (r : ℝ)) := by
  let R := fun g => (diagnostic g : ℝ)
  have A : (1-(r : ℝ))*R k3 + r*R k2 < (L e : ℝ) := by unfold R; exact_mod_cast a
  have B : (U e : ℝ) < (1-(r : ℝ))*R major + r*R minor := by unfold R; exact_mod_cast b
  have h13 : R k1 ≤ R k3 := by unfold R; exact_mod_cast (by decide +kernel : diagnostic k1 ≤ diagnostic k3)
  have h32 : R k3 < R k2 := by unfold R; exact_mod_cast (by decide +kernel : diagnostic k3 < diagnostic k2)
  have hm : R major < R minor := by unfold R; exact_mod_cast (by decide +kernel : diagnostic major < diagnostic minor)
  constructor
  · rintro p ⟨x,y,⟨hx,_,_,_,_,t⟩,lo,_⟩
    change (L e : ℝ) ≤ x*R k1+y*R k3+0*R major+p*R k2+0*R minor at lo
    apply (mul_lt_mul_iff_left₀ (sub_pos.mpr h32)).mp
    linarith only [A,lo,congrArg (· * R k3) t,mul_le_mul_of_nonneg_left h13 hx]
  · rintro p ⟨_,_,hi⟩
    change 0*R k1+0*R k3+(1-p)*R major+0*R k2+p*R minor ≤ (U e : ℝ) at hi
    apply (mul_lt_mul_iff_left₀ (sub_pos.mpr hm)).mp
    linarith only [hi,B]

theorem no_common : ¬ agree below := by
  rintro ⟨p,h,k⟩
  have z := split (r := cut) (e := below) (by decide +kernel) (by decide +kernel)
  exact (z.1 p h).asymm (z.2 p k)

def between (e r : ℚ) (a b : ℚ) : Prop :=
  L e ≤ (1-r)*a + r*b ∧ (1-r)*a + r*b ≤ U e

theorem separate_fit {e p q : ℚ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (a : between e p (diagnostic k3) (diagnostic k2))
    (b : between e q (diagnostic major) (diagnostic minor)) :
    K e p ∧ S e q := by
  have hp' : 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have hq' : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 := by exact_mod_cast hq
  refine ⟨⟨0,1-p,⟨le_rfl,sub_nonneg.mpr hp'.2,le_rfl,hp'.1,le_rfl,by ring⟩,?_⟩,
    ⟨le_rfl,le_rfl,sub_nonneg.mpr hq'.2,le_rfl,hq'.1,by ring⟩,?_⟩
  · simp only [band,mean,zero_mul,zero_add,add_zero]
    unfold between at a
    exact_mod_cast a
  · simp only [band,mean,zero_mul,zero_add,add_zero]
    unfold between at b
    exact_mod_cast b

theorem common : agree above := by
  refine ⟨↑cut, separate_fit (p := cut) (q := cut) ?_ ?_ ?_ ?_⟩ <;>
    first | decide +kernel | (unfold between; decide +kernel)

theorem bracket {e : ℚ} (he : 0 ≤ e) (hf : e < center) :
    (e ≤ below → ¬ agree e) ∧ (above ≤ e → agree e) :=
  ⟨fun h a => no_common (mono he h (by decide +kernel) a),
   fun h => mono (by decide +kernel) h hf common⟩

theorem estimates :
    K (39/1000) (25/1000) ∧ S (39/1000) (20/1000) ∧
    ¬ agree (39/1000) ∧ agree (110/1000) := by
  have ex := separate_fit (e := 39/1000) (p := 25/1000) (q := 20/1000)
    (by decide +kernel) (by decide +kernel) (by unfold between; decide +kernel)
    (by unfold between; decide +kernel)
  have k : K (39/1000) (25/1000) := by simpa using ex.1
  have s : S (39/1000) (20/1000) := by simpa using ex.2
  exact ⟨k,s,fun h => no_common (mono (by decide +kernel) (by decide +kernel)
    (by decide +kernel) h),mono (by decide +kernel) (by decide +kernel) (by decide +kernel) common⟩

assert_kernel_only mono
assert_kernel_only split
assert_kernel_only no_common
assert_kernel_only separate_fit
assert_kernel_only common
assert_kernel_only bracket
assert_kernel_only estimates
end
end TetraStereo.Engine.RingStrychnineAgreement

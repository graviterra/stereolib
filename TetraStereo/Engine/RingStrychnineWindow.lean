import Mathlib.Tactic.Ring
import TetraStereo.Engine.RingStrychnine

/-!
# Strychnine. Exact attainable ring-F population under two distance bands

Table S3 in Sternberg and Witter, doi:10.3390/molecules27227987, reports
effective distances 1.795 and 3.596 Å from Kolmer et al. We choose hard bands
of ±0.05 and ±0.11 Å using the tabulated error estimates. They carry no
confidence interpretation. The weights on the five geometry templates are
free. Two calculation methods are pooled as a geometric library.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingStrychnineWindow
open RingGeometryScreen RingProtonSignal RingStrychnine
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

/-- Weights in the order k1, k3, major, k2, minor. The last two have
positive F twist, by labels and orientations. -/
def simplex (x y z u v : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ u ∧ 0 ≤ v ∧ x+y+z+u+v = 1

def mean (s : Geometry → ℚ) (x y z u v : ℝ) :=
  x*s k1 + y*s k3 + z*s major + u*s k2 + v*s minor

def band (s : Geometry → ℚ) (lo hi : ℚ) (x y z u v : ℝ) : Prop :=
  (lo : ℝ) ≤ mean s x y z u v ∧ mean s x y z u v ≤ (hi : ℝ)

def shortOK := band geminal (rate (1845000^2)) (rate (1745000^2))
def low := rate (3706000^2)
def high := rate (3486000^2)
def longOK := band diagnostic low high

theorem automatic {x y z u v : ℝ} (w : simplex x y z u v) : shortOK x y z u v := by
  let L : ℝ := ↑(rate (1845000^2))
  let U : ℝ := ↑(rate (1745000^2))
  have all (t : ℝ) (ht : 0 ≤ t) (g : Geometry)
      (b : rate (1845000^2) ≤ geminal g ∧ geminal g ≤ rate (1745000^2)) :
      t*L ≤ t*(geminal g : ℝ) ∧ t*(geminal g : ℝ) ≤ t*U :=
    ⟨mul_le_mul_of_nonneg_left (by unfold L; exact_mod_cast b.1) ht,
     mul_le_mul_of_nonneg_left (by unfold U; exact_mod_cast b.2) ht⟩
  obtain ⟨hx,hy,hz,hu,hv,h⟩ := w
  have ha := all x hx k1 (by decide +kernel)
  have hb := all y hy k3 (by decide +kernel)
  have hc := all z hz major (by decide +kernel)
  have hd := all u hu k2 (by decide +kernel)
  have he := all v hv minor (by decide +kernel)
  change L ≤ _ ∧ _ ≤ U
  unfold mean
  constructor <;> linarith only [ha,hb,hc,hd,he,congrArg (· * L) h,congrArg (· * U) h]

/-- Even at zero tolerance on the short moment of k1, every mass works. -/
def theta : ℚ := (geminal k1 - geminal minor) / (geminal k2 - geminal minor)
theorem balance : 0 < theta ∧ theta < 1 ∧
    theta * geminal k2 + (1-theta) * geminal minor = geminal k1 := by
  decide +kernel

theorem all_fractions (p : ℝ) (h : 0 ≤ p) (k : p ≤ 1) :
    ∃ x y z u v, simplex x y z u v ∧ u+v=p ∧
      mean geminal x y z u v = (geminal k1 : ℝ) := by
  have a : 0 < (theta : ℝ) := by exact_mod_cast balance.1
  have b : (theta : ℝ) < 1 := by exact_mod_cast balance.2.1
  have e : (theta : ℝ) * geminal k2 + (1-(theta : ℝ))*geminal minor = geminal k1 := by
    exact_mod_cast balance.2.2
  refine ⟨1-p,0,0,p*theta,p*(1-theta),⟨sub_nonneg.mpr k,le_rfl,le_rfl,
    mul_nonneg h a.le,mul_nonneg h (sub_nonneg.mpr b.le),by ring⟩,by ring,?_⟩
  unfold mean
  linarith only [congrArg (p * ·) e]

def first := (low - diagnostic major) / (diagnostic minor - diagnostic major)
def last := (high - diagnostic k1) / (diagnostic k2 - diagnostic k1)

theorem numeric :
    12716/1000000 < first ∧ first < 12717/1000000 ∧
    36597/1000000 < last ∧ last < 36598/1000000 ∧
    0 < first ∧ first < last ∧ last < 1 := by decide +kernel

/-- This quantifies over every real distribution on the library. -/
def fits (p : ℝ) := ∃ x y z u v, simplex x y z u v ∧ u+v=p ∧
    shortOK x y z u v ∧ longOK x y z u v

theorem supported (p : ℝ) (h : fits p) : (first : ℝ) ≤ p ∧ p ≤ (last : ℝ) := by
  obtain ⟨x,y,z,u,v,⟨hx,hy,hz,hu,hv,ht⟩,rfl,_,hlo,hhi⟩ := h
  let R := fun g => (diagnostic g : ℝ)
  have ac : R k1 < R major := by unfold R; exact_mod_cast (by decide +kernel : diagnostic k1 < diagnostic major)
  have ab : R k1 < R k3 := by unfold R; exact_mod_cast (by decide +kernel : diagnostic k1 < diagnostic k3)
  have bc : R k3 < R major := by unfold R; exact_mod_cast (by decide +kernel : diagnostic k3 < diagnostic major)
  have de : R k2 < R minor := by unfold R; exact_mod_cast (by decide +kernel : diagnostic k2 < diagnostic minor)
  have ce : R major < R minor := by unfold R; exact_mod_cast (by decide +kernel : diagnostic major < diagnostic minor)
  have ad : R k1 < R k2 := by unfold R; exact_mod_cast (by decide +kernel : diagnostic k1 < diagnostic k2)
  change (low : ℝ) ≤ x*R k1+y*R k3+z*R major+u*R k2+v*R minor at hlo
  change x*R k1+y*R k3+z*R major+u*R k2+v*R minor ≤ (high : ℝ) at hhi
  unfold first last
  push_cast
  constructor
  · apply (div_le_iff₀ (sub_pos.mpr ce)).mpr
    linarith only [hlo,congrArg (· * R major) ht,mul_le_mul_of_nonneg_left ac.le hx,
      mul_le_mul_of_nonneg_left bc.le hy, mul_le_mul_of_nonneg_left de.le hu]
  · apply (le_div_iff₀ (sub_pos.mpr ad)).mpr
    linarith only [hhi,congrArg (· * R k1) ht,mul_le_mul_of_nonneg_left ab.le hy,
      mul_le_mul_of_nonneg_left ac.le hz, mul_le_mul_of_nonneg_left de.le hv]

/-- The two endpoints use different positive-twist conformers. Convex
interpolation gives a witness for every intermediate population. -/
theorem window (p : ℝ) : fits p ↔ (first : ℝ) ≤ p ∧ p ≤ (last : ℝ) := by
  refine ⟨supported p, ?_⟩
  rintro ⟨hp,hq⟩
  let a : ℝ := first
  let b : ℝ := last
  have ha : 0 ≤ a := by
    unfold a
    exact_mod_cast numeric.2.2.2.2.1.le
  have hb : b ≤ 1 := by
    unfold b
    exact_mod_cast numeric.2.2.2.2.2.2.le
  have hab : a < b := by
    unfold a b
    exact_mod_cast numeric.2.2.2.2.2.1
  let t := (p-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hab.le)
  have hu : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith only [show p ≤ b from hq])
  have e : p-a=t*(b-a) := (div_mul_cancel₀ _ (sub_pos.mpr hab).ne').symm
  have wt : simplex (t*(1-b)) 0 ((1-t)*(1-a)) (t*b) ((1-t)*a) :=
    ⟨mul_nonneg ht (sub_nonneg.mpr hb),le_rfl,
     mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (hab.le.trans hb)),
     mul_nonneg ht (ha.trans hab.le),mul_nonneg (sub_nonneg.mpr hu) ha,by ring⟩
  refine ⟨_,_,_,_,_, wt,by linarith only [e],automatic wt,?_⟩
  have L : (1-a)*diagnostic major + a*diagnostic minor = (low : ℝ) := by
    unfold a
    exact_mod_cast (by decide +kernel :
      (1-first)*diagnostic major + first*diagnostic minor = low)
  have U : (1-b)*diagnostic k1 + b*diagnostic k2 = (high : ℝ) := by
    unfold b
    exact_mod_cast (by decide +kernel :
      (1-last)*diagnostic k1 + last*diagnostic k2 = high)
  have gap : (low : ℝ) ≤ high := by exact_mod_cast (by decide +kernel : low ≤ high)
  unfold longOK band mean
  constructor <;> linarith only [congrArg ((1-t) * ·) L,congrArg (t * ·) U,
    mul_le_mul_of_nonneg_left gap ht,mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr hu)]

/-- Use the very same reference k1 as for all_fractions. No interval from
the experimental table enters this second, synthetic comparison. -/
theorem separates {x y z u v ε : ℝ} (w : simplex x y z u v)
    (allow : mean diagnostic x y z u v ≤ (1+ε)*diagnostic k1) :
    54 * (u+v) ≤ ε := by
  obtain ⟨hx,hy,hz,hu,hv,ht⟩ := w
  let R := fun g => (diagnostic g : ℝ)
  have pos : 0 < R k1 := by unfold R; exact_mod_cast (by decide +kernel : 0 < diagnostic k1)
  have a : R k1 ≤ R k3 := by unfold R; exact_mod_cast (by decide +kernel : diagnostic k1 ≤ diagnostic k3)
  have b : R k1 ≤ R major := by unfold R; exact_mod_cast (by decide +kernel : diagnostic k1 ≤ diagnostic major)
  have c : 55*R k1 ≤ R k2 := by unfold R; exact_mod_cast (by decide +kernel : 55*diagnostic k1 ≤ diagnostic k2)
  have d : 55*R k1 ≤ R minor := by unfold R; exact_mod_cast (by decide +kernel : 55*diagnostic k1 ≤ diagnostic minor)
  change x*R k1+y*R k3+z*R major+u*R k2+v*R minor ≤ (1+ε)*R k1 at allow
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith only [allow,congrArg (· * R k1) ht,mul_le_mul_of_nonneg_left a hy,
    mul_le_mul_of_nonneg_left b hz,mul_le_mul_of_nonneg_left c hu,mul_le_mul_of_nonneg_left d hv]

assert_kernel_only separates
assert_kernel_only automatic
assert_kernel_only balance
assert_kernel_only all_fractions
assert_kernel_only numeric
assert_kernel_only supported
assert_kernel_only window
end
end TetraStereo.Engine.RingStrychnineWindow

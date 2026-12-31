import TetraStereo.Engine.RingStrychnineWindow
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# A three-contact consistency threshold with an unknown scale

Sternberg and Witter, doi:10.3390/molecules27227987, supplementary Table S3,
Experiment column. The contacts from H23b to H11b, H22 and H20b are
3.596 ± 0.11, 2.37 ± 0.05 and 4.774 ± 0.11 Å. Scale all three half-widths
by the same t. Take H20b to be site 35, the C20 proton nearer to H22.
The mapping to the experiment and the common intensity scale are assumptions.
The first compatible population on this fixed library is a property of the
hard intervals and carries no statistical coverage interpretation.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactRatioPanel
open RingStrychnineWindow RingStrychnine RingProtonSignal RingGeometryScreen
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def third (g : Geometry) := signal g 35 32

/-- Check the site convention against the coordinate order, signed volume
and proximity to H22. These checks do not assign an experimental peak. -/
theorem sites :
    sourceRow[35]? = some 39 ∧ (19,35) ∈ edges ∧ (19,34) ∈ edges ∧
    rows.all (fun g => decide (0 < vol g 20 15 35 34) &&
      decide (d2 g 35 41 < d2 g 34 41)) = true := by decide +kernel

def determinant := reference k3 * diagnostic minor - reference minor * diagnostic k3
def a := (third k3 * diagnostic minor - third minor * diagnostic k3) / determinant
def b := (reference k3 * third minor - reference minor * third k3) / determinant
def slack (g : Geometry) := third g - (a * reference g + b * diagnostic g)

theorem rows_support :
    0 < a ∧ 0 < b ∧ 1 ≤ 2 * slack k1 ∧ slack k3 = 0 ∧
    1 ≤ 2 * slack major ∧ 1 ≤ 2 * slack k2 ∧ slack minor = 0 := by
  decide +kernel

theorem coeff_pos : (0 : ℝ) < a ∧ (0 : ℝ) < b := by
  exact ⟨by exact_mod_cast rows_support.1, by exact_mod_cast rows_support.2.1⟩

/-- Quantitative support inequality for arbitrary nonnegative scaled weights.
Equality on the supporting plane forces all three outsider masses to vanish. -/
theorem supporting {x y z u v : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    x + z + u ≤ 2 * (mean third x y z u v -
      ((a : ℝ) * mean reference x y z u v + (b : ℝ) * mean diagnostic x y z u v)) := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄,h₅⟩ := rows_support
  have out (g : Geometry) (s : ℝ) (hs : 0 ≤ s) (h : 1 ≤ 2 * slack g) :
      s * 1 ≤ s * (2 * (slack g : ℝ)) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) hs
  have h : x + z + u ≤ 2 * mean slack x y z u v := by
    unfold mean
    rw [h₂,h₅]
    push_cast
    linarith only [out k1 x hx h₁, out major z hz h₃, out k2 u hu h₄]
  refine h.trans_eq ?_
  unfold mean slack
  push_cast
  ring

/-- Distance arguments in thousandths of an ångström. -/
def intensity (d : ℝ) := 10^24 / d^6
def l (t : ℝ) := intensity (3596 + 110*t)
def r (t : ℝ) := intensity (2370 + 50*t)
def h (t : ℝ) := intensity (4774 - 110*t)
def gap (t : ℝ) := h t - ((a : ℝ) * r t + (b : ℝ) * l t)

/-- Variables are the normalized weights multiplied by one unknown positive
gain. The gain is their sum, so normalization is reversible. -/
structure Fit (t x y z u v : ℝ) : Prop where
  nonneg : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ u ∧ 0 ≤ v
  gain : 0 < x+y+z+u+v
  long : l t ≤ mean diagnostic x y z u v ∧ mean diagnostic x y z u v ≤ l (-t)
  ref : r t ≤ mean reference x y z u v ∧ mean reference x y z u v ≤ r (-t)
  last : h (-t) ≤ mean third x y z u v ∧ mean third x y z u v ≤ h t

theorem necessary {t x y z u v : ℝ} (f : Fit t x y z u v) : 0 ≤ gap t := by
  obtain ⟨hx,_,hz,hu,_⟩ := f.nonneg
  unfold gap
  linarith only [hx,hz,hu,supporting (y := y) (v := v) hx hz hu,f.last.2,
    mul_le_mul_of_nonneg_left f.ref.1 coeff_pos.1.le,
    mul_le_mul_of_nonneg_left f.long.1 coeff_pos.2.le]

private theorem decreases {x y : ℝ} (hx : 0 < x) (lt : x < y) :
    intensity y < intensity x :=
  div_lt_div_of_pos_left (by norm_num) (pow_pos hx _) (pow_lt_pow_left₀ lt hx.le (by decide))

private theorem ordered {s t : ℝ} (hs : -1 ≤ s) (ht : t ≤ 1) (lt : s < t) :
    l t < l s ∧ r t < r s ∧ h s < h t := by
  unfold l r h
  exact ⟨decreases (by linarith) (by linarith), decreases (by linarith) (by linarith),
    decreases (by linarith) (by linarith)⟩

theorem increasing {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (lt : s < t) : gap s < gap t := by
  obtain ⟨dl,dr,dh⟩ := ordered (by linarith : -1 ≤ s) ht lt
  exact sub_lt_sub dh (add_lt_add (mul_lt_mul_of_pos_left dr coeff_pos.1)
    (mul_lt_mul_of_pos_left dl coeff_pos.2))

def left : ℚ := 37295270878837 / 100000000000000
def right : ℚ := 37295270878838 / 100000000000000
def lQ (t : ℚ) := 10^24 / (3596 + 110*t)^6
def rQ (t : ℚ) := 10^24 / (2370 + 50*t)^6
def hQ (t : ℚ) := 10^24 / (4774 - 110*t)^6

theorem bracket :
    0 < left ∧ left < right ∧ right < 1 ∧
    hQ left - (a * rQ left + b * lQ left) < 0 ∧
    0 < hQ right - (a * rQ right + b * lQ right) := by decide +kernel

private theorem gap_cast (t : ℚ) :
    gap t = ↑(hQ t - (a * rQ t + b * lQ t)) := by
  unfold gap h r l intensity hQ rQ lQ
  push_cast
  rfl

theorem root_exists : ∃ t ∈ Set.Ioo (left : ℝ) (right : ℝ), gap t = 0 := by
  obtain ⟨hl,hlr,hr,sl,sr⟩ := bracket
  have lo : (0 : ℝ) < left := by exact_mod_cast hl
  have hi : (right : ℝ) < 1 := by exact_mod_cast hr
  have le : (left : ℝ) ≤ right := by exact_mod_cast hlr.le
  have cont : ContinuousOn gap (Set.Icc (left : ℝ) (right : ℝ)) := by
    unfold gap l r h intensity
    apply ContinuousOn.sub
    · apply ContinuousOn.div <;> try fun_prop
      exact fun t ht => (pow_pos (by linarith only [hi,ht.2] : 0 < 4774 - 110*t) 6).ne'
    · apply ContinuousOn.add
      · apply continuousOn_const.mul
        apply ContinuousOn.div <;> try fun_prop
        exact fun t ht => (pow_pos (by linarith only [lo,ht.1] : 0 < 2370 + 50*t) 6).ne'
      · apply continuousOn_const.mul
        apply ContinuousOn.div <;> try fun_prop
        exact fun t ht => (pow_pos (by linarith only [lo,ht.1] : 0 < 3596 + 110*t) 6).ne'
  apply intermediate_value_Ioo le cont
  rw [gap_cast,gap_cast]
  exact ⟨by exact_mod_cast sl, by exact_mod_cast sr⟩

def threshold := Classical.choose root_exists
theorem isolated : threshold ∈ Set.Ioo (left : ℝ) (right : ℝ) ∧ gap threshold = 0 :=
  Classical.choose_spec root_exists

theorem domain : 0 < threshold ∧ threshold < 1 :=
  ⟨lt_trans (by exact_mod_cast bracket.1) isolated.1.1,
    lt_trans isolated.1.2 (by exact_mod_cast bracket.2.2.1)⟩

/-- Invert the K3 and minor columns on the R and L coordinates. -/
def c := diagnostic minor / determinant
def d := reference minor / determinant
def e := reference k3 / determinant
def f := diagnostic k3 / determinant
def yStar := (c : ℝ) * r threshold - (d : ℝ) * l threshold
def vStar := (e : ℝ) * l threshold - (f : ℝ) * r threshold

private theorem boundsQ :
    0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    82253533612 < (c*rQ right - d*lQ left)*10^11 ∧
    (c*rQ left - d*lQ right)*10^11 < 82253533613 ∧
    2038410922 < (e*lQ right - f*rQ left)*10^11 ∧
    (e*lQ left - f*rQ right)*10^11 < 2038410923 := by decide +kernel

theorem bounds :
    82253533612 < yStar*10^11 ∧ yStar*10^11 < 82253533613 ∧
    2038410922 < vStar*10^11 ∧ vStar*10^11 < 2038410923 := by
  have lo : (-1 : ℝ) ≤ left := by
    have pos : (0 : ℝ) < left := by exact_mod_cast bracket.1
    linarith
  have hi : (right : ℝ) ≤ 1 := by exact_mod_cast bracket.2.2.1.le
  obtain ⟨ll,rl,_⟩ := ordered lo domain.2.le isolated.1.1
  obtain ⟨lr,rr,_⟩ := ordered (by linarith only [domain.1] : -1 ≤ threshold) hi isolated.1.2
  have lc (t : ℚ) : l t = ↑(lQ t) := by unfold l intensity lQ; push_cast; rfl
  have rc (t : ℚ) : r t = ↑(rQ t) := by unfold r intensity rQ; push_cast; rfl
  rw [lc] at ll lr
  rw [rc] at rl rr
  obtain ⟨hc,hd,he,hf,yl,yh,vl,vh⟩ := boundsQ
  have cp : (0 : ℝ) < c := by exact_mod_cast hc
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have ep : (0 : ℝ) < e := by exact_mod_cast he
  have fp : (0 : ℝ) < f := by exact_mod_cast hf
  have step {p q s t i j : ℝ} (pi : 0 < i) (pj : 0 < j) (pq : p < q) (ts : t < s) :
      (i*p-j*s)*10^11 < (i*q-j*t)*10^11 :=
    mul_lt_mul_of_pos_right (sub_lt_sub (mul_lt_mul_of_pos_left pq pi)
      (mul_lt_mul_of_pos_left ts pj)) (by norm_num)
  exact ⟨lt_trans (by exact_mod_cast yl) (step cp dp rr ll),
    lt_trans (step cp dp rl lr) (by exact_mod_cast yh),
    lt_trans (by exact_mod_cast vl) (step ep fp lr rl),
    lt_trans (step ep fp ll rr) (by exact_mod_cast vh)⟩

theorem population :
    0 < yStar ∧ 0 < vStar ∧
    2418274881/10^11 < vStar/(yStar+vStar) ∧ vStar/(yStar+vStar) < 2418274883/10^11 := by
  obtain ⟨yl,yh,vl,vh⟩ := bounds
  have yp : 0 < yStar := by linarith
  have vp : 0 < vStar := by linarith
  refine ⟨yp,vp,(lt_div_iff₀ (add_pos yp vp)).mpr ?_,(div_lt_iff₀ (add_pos yp vp)).mpr ?_⟩ <;>
    linarith

private theorem combine (s : Geometry → ℚ) :
    mean s 0 yStar 0 0 vStar =
      r threshold * ↑(c*s k3 - f*s minor) + l threshold * ↑(e*s minor - d*s k3) := by
  unfold mean yStar vStar
  push_cast
  ring

theorem attained : Fit threshold 0 yStar 0 0 vStar := by
  have hl : mean diagnostic 0 yStar 0 0 vStar = l threshold := by
    rw [combine, show c*diagnostic k3 - f*diagnostic minor = 0 by decide +kernel,
      show e*diagnostic minor - d*diagnostic k3 = 1 by decide +kernel]
    simp
  have hr : mean reference 0 yStar 0 0 vStar = r threshold := by
    rw [combine, show c*reference k3 - f*reference minor = 1 by decide +kernel,
      show e*reference minor - d*reference k3 = 0 by decide +kernel]
    simp
  have hh : mean third 0 yStar 0 0 vStar = h threshold := by
    rw [combine, show c*third k3 - f*third minor = a by decide +kernel,
      show e*third minor - d*third k3 = b by decide +kernel]
    have eq := isolated.2
    unfold gap at eq
    linarith only [eq]
  obtain ⟨dl,dr,dh⟩ := ordered (by linarith only [domain.2] : -1 ≤ -threshold)
    domain.2.le (by linarith only [domain.1])
  obtain ⟨yp,vp,_⟩ := population
  exact ⟨⟨le_rfl,yp.le,le_rfl,le_rfl,vp.le⟩,by linarith only [yp,vp],
    ⟨hl.ge,hl.le.trans dl.le⟩,⟨hr.ge,hr.le.trans dr.le⟩,⟨dh.le.trans hh.ge,hh.le⟩⟩

theorem first_fit {t x y z u v : ℝ} (ht : 0 ≤ t) (w : Fit t x y z u v) :
    threshold ≤ t := by
  by_contra! lt
  exact (increasing ht domain.2.le lt).not_ge (isolated.2.le.trans (necessary w))

theorem unique {x y z u v : ℝ} (w : Fit threshold x y z u v) :
    x = 0 ∧ y = yStar ∧ z = 0 ∧ u = 0 ∧ v = vStar := by
  obtain ⟨hx,_,hz,hu,_⟩ := w.nonneg
  have supp := supporting (y := y) (v := v) hx hz hu
  have eq := isolated.2
  unfold gap at eq
  have ra := mul_le_mul_of_nonneg_left w.ref.1 coeff_pos.1.le
  have lb := mul_le_mul_of_nonneg_left w.long.1 coeff_pos.2.le
  have tight : x = 0 ∧ z = 0 ∧ u = 0 ∧
      mean reference x y z u v = r threshold ∧ mean diagnostic x y z u v = l threshold := by
    refine ⟨?_,?_,?_,mul_left_cancel₀ coeff_pos.1.ne' ?_,mul_left_cancel₀ coeff_pos.2.ne' ?_⟩ <;>
      linarith only [hx,hz,hu,supp,eq,ra,lb,w.last.2]
  obtain ⟨rfl,rfl,rfl,hr,hl⟩ := tight
  have inv (i j : ℚ) :
      (i : ℝ)*r threshold - (j : ℝ)*l threshold =
      y * ↑(i*reference k3 - j*diagnostic k3) + v * ↑(i*reference minor - j*diagnostic minor) := by
    rw [← hr,← hl]
    unfold mean
    push_cast
    ring
  have yy := inv c d
  have vv := inv f e
  rw [show c*reference k3 - d*diagnostic k3 = 1 by decide +kernel,
      show c*reference minor - d*diagnostic minor = 0 by decide +kernel] at yy
  rw [show f*reference k3 - e*diagnostic k3 = 0 by decide +kernel,
      show f*reference minor - e*diagnostic minor = -1 by decide +kernel] at vv
  push_cast at yy vv
  refine ⟨rfl,?_,rfl,rfl,?_⟩
  · unfold yStar
    linarith only [yy]
  · unfold vStar
    linarith only [vv]

assert_kernel_only sites
assert_kernel_only rows_support
assert_kernel_only supporting
assert_kernel_only necessary
assert_kernel_only increasing
assert_kernel_only bracket
assert_kernel_only root_exists
assert_kernel_only isolated
assert_kernel_only bounds
assert_kernel_only population
assert_kernel_only attained
assert_kernel_only first_fit
assert_kernel_only unique
end
end TetraStereo.Engine.RingContactRatioPanel

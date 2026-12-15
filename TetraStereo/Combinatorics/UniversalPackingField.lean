import TetraStereo.Combinatorics.UniversalPackingFieldBase
import TetraStereo.Combinatorics.UniversalPackingTrial
import TetraStereo.Combinatorics.UniversalPackingTrilateration

/-!
# At most one quadratic extension for each local correction

The two-anchor formula uses several square roots syntactically. Its center
and squared height lie in the old field. Combining the height and inverse
radial norm leaves a single multiplier with square in that field. The same
bound holds for the one-anchor and three-anchor formulas. These statements
concern the total functions, independently of geometric regularity.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip Hinge
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {K : Subfield ℝ} {x a b c u v : V} {r s t : ℝ}

private theorem two_mem (K : Subfield ℝ) : (2 : ℝ) ∈ K := by
  rw [← one_add_one_eq_two]
  exact K.add_mem K.one_mem K.one_mem

private theorem radial_field (h : QuadraticTower n K) (ha : InField K a)
    (hv : InField K v) (hr : r^2 ∈ K) :
    ∃ L, QuadraticTower (n+1) L ∧ K ≤ L ∧ InField L (a + r • (‖v‖⁻¹ • v)) := by
  rw [smul_smul]
  apply h.update ha hv
  rw [mul_pow,inv_pow]
  exact K.mul_mem hr (K.inv_mem hv.norm_sq)

theorem mono_field_of_mem (h : QuadraticTower n K) (hr : r ∈ K)
    (hx : InField K x) (ha : InField K a) :
    ∃ L, QuadraticTower (n+1) L ∧ K ≤ L ∧ InField L (mono r x a) :=
  radial_field h ha (hx.sub ha) (sqrt_sq_mem hr)

theorem duo_field_of_mem (h : QuadraticTower n K) (hr : r ∈ K) (hs : s ∈ K)
    (hx : InField K x) (ha : InField K a) (hb : InField K b) :
    ∃ L, QuadraticTower (n+1) L ∧ K ≤ L ∧ InField L (duo r s x a b) := by
  let R := Real.sqrt r
  let S := Real.sqrt s
  have hR : R^2 ∈ K := sqrt_sq_mem hr
  have hS : S^2 ∈ K := sqrt_sq_mem hs
  have hd := hb.sub ha
  have hf : fraction a b R S ∈ K :=
    K.div_mem (K.sub_mem (K.add_mem hR hd.norm_sq) hS) (K.mul_mem (two_mem K) hd.norm_sq)
  have hh : height a b R S ^ 2 ∈ K :=
    sqrt_sq_mem (K.sub_mem hR (K.mul_mem (K.pow_mem hf 2) hd.norm_sq))
  have hc : InField K (center a b R S) := ha.add (hd.smul hf)
  have hw := hx.sub hc
  have hp : InField K (radialProjection (x-center a b R S) (b-a)) :=
    hw.sub (hd.smul (K.div_mem (hd.inner hw) hd.norm_sq))
  exact radial_field h hc hp hh

theorem tri_field_of_mem (h : QuadraticTower n K) (hr : r ∈ K) (hs : s ∈ K) (ht : t ∈ K)
    (hx : InField K x) (ha : InField K a) (hb : InField K b) (hc : InField K c) :
    ∃ L, QuadraticTower (n+1) L ∧ K ≤ L ∧ InField L (tri r s t x a b c) := by
  have hu := hb.sub ha
  have hv := hc.sub ha
  have hn := hu.cross hv
  have hi := K.inv_mem hn.norm_sq
  have hk : Tri.moment r s (b-a) ∈ K :=
    K.div_mem (K.sub_mem (K.add_mem hr hu.norm_sq) hs) (two_mem K)
  have hl : Tri.moment r t (c-a) ∈ K :=
    K.div_mem (K.sub_mem (K.add_mem hr hv.norm_sq) ht) (two_mem K)
  have hf : InField K (Tri.foot r s t (b-a) (c-a)) :=
    (hn.cross ((hu.smul hl).sub (hv.smul hk))).smul hi
  have hw : InField K (Tri.offset (x-a) (b-a) (c-a)) :=
    (hn.smul (hn.inner (hx.sub ha))).smul hi
  rw [tri,Tri.place,← add_assoc]
  exact h.update (ha.add hf) hw (sqrt_sq_mem (K.div_mem (K.sub_mem hr hf.norm_sq) hw.norm_sq))

theorem mono_field (r : ℚ) (h : QuadraticTower n K) (hx : InField K x) (ha : InField K a) :
    ∃ L, QuadraticTower (n+1) L ∧ K ≤ L ∧ InField L (mono r x a) :=
  mono_field_of_mem h (SubfieldClass.ratCast_mem K r) hx ha

theorem duo_field (r s : ℚ) (h : QuadraticTower n K)
    (hx : InField K x) (ha : InField K a) (hb : InField K b) :
    ∃ L, QuadraticTower (n+1) L ∧ K ≤ L ∧ InField L (duo r s x a b) :=
  duo_field_of_mem h (SubfieldClass.ratCast_mem K r) (SubfieldClass.ratCast_mem K s) hx ha hb

theorem tri_field (r s t : ℚ) (h : QuadraticTower n K)
    (hx : InField K x) (ha : InField K a) (hb : InField K b) (hc : InField K c) :
    ∃ L, QuadraticTower (n+1) L ∧ K ≤ L ∧ InField L (tri r s t x a b c) :=
  tri_field_of_mem h (SubfieldClass.ratCast_mem K r) (SubfieldClass.ratCast_mem K s)
    (SubfieldClass.ratCast_mem K t) hx ha hb hc

assert_kernel_only mono_field_of_mem
assert_kernel_only duo_field_of_mem
assert_kernel_only tri_field_of_mem
assert_kernel_only mono_field
assert_kernel_only duo_field
assert_kernel_only tri_field
end
end TetraStereo.Combinatorics.Universal.Packing

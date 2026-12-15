import TetraStereo.Combinatorics.UniversalPackingTightDepth

/-!
# Optimizing the two bounds for a common angular tolerance

Take r² = L/(8w) with L the lower squared span and w the width.
The resulting necessary cubic has exactly one real root. Its lower
bound on tolerance does not assert existence of a matching cage.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Hinge Hinge.Gap

def tightCubic (x : ℝ) := 108*x^3-216*x^2+135*x-16

theorem tightCubic_form (x : ℝ) :
    tightCubic x = 27*(x-4*(1/3-x)^2*(4/3-x)) := by unfold tightCubic; ring

theorem tightCubic_mono : StrictMonoOn tightCubic (Set.Iic (1/3:ℝ)) := by
  intro x hx y hy h
  change y ≤ 1/3 at hy
  have a : (1/3-y)^2*(4/3-y) ≤ (1/3-x)^2*(4/3-x) := by
    have h1 : 0 ≤ 1/3-y := by linarith
    have h2 : 0 ≤ 4/3-y := by linarith
    gcongr
  rw [tightCubic_form,tightCubic_form]
  linarith only [h,a]

theorem tightCubic_large {x : ℝ} (hx : 1/3 ≤ x) : 0 < tightCubic x := by
  rw [tightCubic_form]
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (2*(x-1/3)-1))]

theorem tightCubic_exists : ∃ x ∈ Set.Icc (0:ℝ) (1/4), tightCubic x = 0 := by
  have cont : Continuous tightCubic := by unfold tightCubic; fun_prop
  exact intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/4) cont.continuousOn
    (show 0 ∈ Set.Icc (tightCubic 0) (tightCubic (1/4)) by norm_num [Set.mem_Icc,tightCubic])

def tightFloor : ℝ := tightCubic_exists.choose

theorem tightFloor_eq : tightCubic tightFloor = 0 := tightCubic_exists.choose_spec.2

private theorem upper : tightFloor ≤ 1/3 :=
  le_trans tightCubic_exists.choose_spec.1.2 (by norm_num)

theorem tightCubic_root {x : ℝ} : tightCubic x = 0 ↔ x = tightFloor := by
  constructor
  · intro h
    have le : x ≤ 1/3 := by
      by_contra! bad
      exact (tightCubic_large bad.le).ne' h
    exact tightCubic_mono.injOn le upper (h.trans tightFloor_eq.symm)
  rintro rfl
  exact tightFloor_eq

theorem tightFloor_interval :
    0.15319008993452060447858945553 < tightFloor ∧ tightFloor < 0.15319008993452060447858945554 := by
  constructor
  · by_contra! bad
    have e := tightCubic_mono.monotoneOn upper (show
      (0.15319008993452060447858945553:ℝ) ≤ 1/3 by norm_num) bad
    rw [tightFloor_eq] at e
    norm_num [tightCubic] at e
  by_contra! bad
  have e := tightCubic_mono.monotoneOn (show
    (0.15319008993452060447858945554:ℝ) ≤ 1/3 by norm_num) upper bad
  rw [tightFloor_eq] at e
  norm_num [tightCubic] at e

variable {P Q : Fin 3 → V} {M : Fin 3 → Fin 3 → V} {δ : ℝ}

theorem Cage.cubic (h : Cage P Q M δ δ) : 0 ≤ tightCubic δ := by
  rcases lt_or_ge δ (1/4) with hw|hw
  · have hd : 0.139 < δ := by linarith only [h.common,jointFloor_interval.1]
    let L := (8/3:ℝ)-2*δ
    have p : 0 < L := by unfold L; linarith
    have dz : 0 < 32*δ := by linarith
    let r := Real.sqrt (L/(32*δ))
    have r2 : r^2 = L/(32*δ) := Real.sq_sqrt (by positivity)
    have rlo : 1/2 ≤ r := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [r2,le_div_iff₀ dz]
      unfold L
      linarith
    have rhi : r ≤ 3/4 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [r2,div_le_iff₀ dz]
      unfold L
      linarith
    have pr : 0 < r := by linarith
    have e := h.tight hw pr (by linarith) (by nlinarith)
    have b : r^2*(32*δ) = L := (eq_div_iff dz.ne').mp r2
    have f : r*(2*(1/3-δ)) ≤ 1/4 := by
      apply le_of_mul_le_mul_right _ p
      unfold L at *
      linarith only [e,b]
    have y := pow_le_pow_left₀ (mul_nonneg pr.le (show 0 ≤ 2*(1/3-δ) by linarith)) f 2
    rw [tightCubic_form]
    unfold L at b
    linarith only [mul_le_mul_of_nonneg_right y dz.le,
      congrArg (fun x : ℝ => x*(1/3-δ)^2) b]
  rcases le_total δ (1/3) with e|e
  · exact tightFloor_eq.ge.trans (tightCubic_mono.monotoneOn upper e
      (tightCubic_exists.choose_spec.1.2.trans hw))
  exact (tightCubic_large e).le

theorem Cage.common_tight (h : Cage P Q M δ δ) : tightFloor ≤ δ := by
  by_contra! bad
  exact (tightCubic_mono (bad.le.trans upper) upper bad).not_ge (tightFloor_eq.le.trans h.cubic)

assert_kernel_only tightCubic_form
assert_kernel_only tightCubic_mono
assert_kernel_only tightCubic_large
assert_kernel_only tightCubic_exists
assert_kernel_only tightFloor_eq
assert_kernel_only tightCubic_root
assert_kernel_only tightFloor_interval
assert_kernel_only Cage.cubic
assert_kernel_only Cage.common_tight
end
end TetraStereo.Combinatorics.Universal.Packing

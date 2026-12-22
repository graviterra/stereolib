import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A preparation and measurement witness for the conditional inclusion implied
by replication. A preparation acts on a detector by a linear map such as
the square root of its density matrix. -/
open MeasureTheory
noncomputable section
namespace GaussianNoise.Witness

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

def row (T : V →ₗ[ℂ] W) (x y z : V) : ℝ :=
  ‖T x‖^2 - 2 * (‖T y‖^2 + ‖T z‖^2)

lemma row_le_one (T : V →ₗ[ℂ] W) {x y z : V} (h : ‖T x‖^2 ≤ 1) :
    row T x y z ≤ 1 := by
  unfold row
  linarith [sq_nonneg ‖T y‖, sq_nonneg ‖T z‖]

lemma weak_row (T : V →ₗ[ℂ] W) {x y z : V} {a b c : ℂ}
    (h : a • x + b • y + c • z = 0)
    (ha : 0 < ‖a‖) (hb : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ ‖a‖) :
    row T x y z ≤ 0 := by
  have h' := congrArg T h
  simp only [map_add, map_smul, map_zero, add_assoc] at h'
  have e := eq_neg_of_add_eq_zero_left h'
  have u : ‖T x‖ ≤ ‖T y‖ + ‖T z‖ := by
    apply le_of_mul_le_mul_left _ ha
    rw [← norm_smul, e, norm_neg, mul_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  unfold row
  nlinarith [sq_le_sq' (by linarith [norm_nonneg (T x)] : -(‖T y‖ + ‖T z‖) ≤ ‖T x‖) u,
    sq_nonneg (‖T y‖ - ‖T z‖)]

theorem two_directions (A B C : V →ₗ[ℂ] W) {x y z : V}
    (inc : z ∈ Submodule.span ℂ ({x,y} : Set V))
    (hA : ‖A x‖^2 ≤ 1) (hB : ‖B y‖^2 ≤ 1) (hC : ‖C z‖^2 ≤ 1) :
    row A x y z + row B y z x + row C z x y ≤ 2 := by
  obtain ⟨a,b,h⟩ := Submodule.mem_span_pair.mp inc
  have eq : a • x + b • y + (-1 : ℂ) • z = 0 := by rw [h]; simp
  have ax : row A x y z ≤ 1 := row_le_one A hA
  have by' : row B y z x ≤ 1 := row_le_one B hB
  have cz : row C z x y ≤ 1 := row_le_one C hC
  have hp : 0 < ‖(-1 : ℂ)‖ := by simp
  by_cases ha : ‖b‖ ≤ ‖a‖ ∧ ‖(-1 : ℂ)‖ ≤ ‖a‖
  · linarith [weak_row A eq (hp.trans_le ha.2) ha.1 ha.2]
  by_cases hb : ‖a‖ ≤ ‖b‖ ∧ ‖(-1 : ℂ)‖ ≤ ‖b‖
  · have q : b • y + (-1 : ℂ) • z + a • x = 0 := by
      rw [add_comm _ (a • x), ← add_assoc]; exact eq
    linarith [weak_row B q (hp.trans_le hb.2) hb.2 hb.1]
  have u : ‖a‖ ≤ ‖(-1 : ℂ)‖ := by
    by_contra! w
    exact (le_total ‖a‖ ‖b‖).elim (fun e => hb ⟨e,w.le.trans e⟩) (fun e => ha ⟨e,w.le⟩)
  have v : ‖b‖ ≤ ‖(-1 : ℂ)‖ := by
    by_contra! w
    exact hb ⟨u.trans w.le,w.le⟩
  have q : (-1 : ℂ) • z + a • x + b • y = 0 := by
    rw [add_assoc, add_comm]; exact eq
  linarith [weak_row C q hp u v]

theorem replication_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (pair triple : Ω → ℝ) (hp : Integrable pair μ) (ht : Integrable triple μ)
    (mono : ∀ᵐ w ∂μ, pair w ≤ triple w)
    {s : ℝ} (pairO7 : ∫ w, pair w ∂μ = s) (tripleO7 : ∫ w, triple w ∂μ = s) :
    ∀ᵐ w ∂μ, triple w = pair w := by
  have hi : Integrable (fun w => triple w - pair w) μ := ht.sub hp
  have hz : ∫ w, triple w - pair w ∂μ = 0 := by
    rw [integral_sub ht hp, pairO7, tripleO7, sub_self]
  have pos : 0 ≤ᵐ[μ] fun w => triple w - pair w := mono.mono fun _ h => sub_nonneg.mpr h
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae pos hi).mp hz] with w hw
  exact sub_eq_zero.mp hw

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cyclically permute a real trine of tensor squares. Use the unnormalised
probe 5x−y−z, then divide squared overlaps by its squared norm. -/
theorem trine_probe (x y z : H)
    (xx : ⟪x,x⟫ = 1) (yy : ⟪y,y⟫ = 1) (zz : ⟪z,z⟫ = 1)
    (xy : ⟪x,y⟫ = 1/4) (xz : ⟪x,z⟫ = 1/4) (yz : ⟪y,z⟫ = 1/4) :
    let u := (5 : ℝ) • x - y - z
    ‖u‖^2 = 45/2 ∧ ⟪u,x⟫^2 / ‖u‖^2 = 9/10 ∧ ⟪u,y⟫ = 0 ∧ ⟪u,z⟫ = 0 := by
  have yx := (real_inner_comm x y).trans xy
  have zx := (real_inner_comm x z).trans xz
  have zy := (real_inner_comm y z).trans yz
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, xx, yy, zz, xy, xz, yz, yx, zx, zy]
  norm_num

theorem trine_gap : 3 * (9/10 : ℝ) - 2 = 7/10 := by norm_num

#print axioms two_directions
#print axioms replication_ae
#print axioms trine_probe
#print axioms trine_gap
end GaussianNoise.Witness

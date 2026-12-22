import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Graviterra — changing block weights without changing the uniformity

On a single block, testing which event integrals vanish recovers the
essential support of its density. An inclusion of supports then gives a
uniform modulus for transferring small weighted integrals of arbitrary
bounded nonnegative functions. No lower bound on positive weights is used.
-/

noncomputable section
namespace Graviterra.Primary

open MeasureTheory Filter Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

structure Density (μ : Measure X) where
  val : X → ℝ
  meas : Measurable val
  int : Integrable val μ
  nonneg : ∀ x, 0 ≤ val x

namespace Density
variable (u v : Density μ)

/-- The support of v is contained in that of u, up to null sets. -/
def Dominates : Prop := ∀ᵐ x ∂μ, u.val x = 0 → v.val x = 0

theorem event_zero {s : Set X} (hs : MeasurableSet s) :
    (∫ x in s, u.val x ∂μ) = 0 ↔ ∀ᵐ x ∂μ, x ∈ s → u.val x = 0 := by
  rw [setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall u.nonneg) u.int.integrableOn]
  exact ae_restrict_iff' hs

theorem dominates_iff : u.Dominates v ↔
    ∀ s : Set X, MeasurableSet s →
      (∫ x in s, u.val x ∂μ) = 0 → (∫ x in s, v.val x ∂μ) = 0 := by
  constructor
  · intro h s hs e
    rw [v.event_zero hs]
    exact (u.event_zero hs |>.mp e).mp
      (h.mono (fun _ hx ha hmem => hx (ha hmem)))
  intro h
  have hs : MeasurableSet {x | u.val x = 0} := measurableSet_eq_fun u.meas measurable_const
  exact (v.event_zero hs).mp (h _ hs ((u.event_zero hs).mpr (Eventually.of_forall fun _ a => a)))

theorem positivity_iff : (∀ᵐ x ∂μ, 0 < u.val x ↔ 0 < v.val x) ↔
    ∀ s : Set X, MeasurableSet s →
      ((∫ x in s, u.val x ∂μ) = 0 ↔ (∫ x in s, v.val x ∂μ) = 0) := by
  constructor
  · intro h s hs
    have uv : u.Dominates v := h.mono (fun x hx e =>
      le_antisymm (le_of_not_gt fun ht => (hx.mpr ht).ne' e) (v.nonneg x))
    have vu : v.Dominates u := h.mono (fun x hx e =>
      le_antisymm (le_of_not_gt fun ht => (hx.mp ht).ne' e) (u.nonneg x))
    exact ⟨(u.dominates_iff v).mp uv s hs, (v.dominates_iff u).mp vu s hs⟩
  intro h
  have uv := (u.dominates_iff v).mpr (fun s hs => (h s hs).mp)
  have vu := (v.dominates_iff u).mpr (fun s hs => (h s hs).mpr)
  exact (uv.and vu).mono (fun x hx => ⟨fun a =>
    lt_of_le_of_ne (v.nonneg x) (fun e => a.ne' (hx.2 e.symm)), fun a =>
    lt_of_le_of_ne (u.nonneg x) (fun e => a.ne' (hx.1 e.symm))⟩)

def excess (n : ℕ) (x : X) := max (v.val x - ((n:ℝ)+1) * u.val x) 0

theorem int_excess (n : ℕ) : Integrable (u.excess v n) μ :=
  (v.int.sub (u.int.const_mul ((n:ℝ)+1))).sup (integrable_zero X ℝ μ)

/-- The positive part of v minus a growing multiple of u has vanishing integral. -/
theorem excess_tendsto (h : u.Dominates v) :
    Tendsto (fun n => ∫ x, u.excess v n x ∂μ) atTop (𝓝 0) := by
  have a (n : ℕ) : ∀ᵐ x ∂μ, ‖u.excess v n x‖ ≤ v.val x := by
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (mul_nonneg (by positivity) (u.nonneg x))) (v.nonneg x)
  have b : ∀ᵐ x ∂μ, Tendsto (fun n => u.excess v n x) atTop (𝓝 (0:ℝ)) := by
    apply h.mono
    intro x hx
    apply tendsto_const_nhds.congr'
    rcases (u.nonneg x).eq_or_lt with e|p
    · exact Eventually.of_forall fun n => by simp [excess, hx e.symm, e.symm]
    obtain ⟨k, hk⟩ := exists_nat_gt (v.val x / u.val x)
    apply (eventually_ge_atTop k).mono
    intro n hn
    have q : v.val x / u.val x ≤ (n:ℝ)+1 :=
      hk.le.trans ((Nat.cast_le.mpr hn).trans (by linarith))
    exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ p).mp q))).symm
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (μ := μ) (F := u.excess v)
      (f := fun _ => (0:ℝ)) v.val (fun n => (u.int_excess v n).1) v.int a b)

theorem weighted {M : ℝ} {d : X → ℝ} (hd : Measurable d)
    (bounds : ∀ x, 0 ≤ d x ∧ d x ≤ M) :
    Integrable (fun x => u.val x * d x) μ := by
  apply (u.int.mul_const M).mono' (u.meas.mul hd).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (u.nonneg x) (bounds x).1)]
    exact mul_le_mul_of_nonneg_left (bounds x).2 (u.nonneg x)

theorem bound (n : ℕ) {M : ℝ} {d : X → ℝ} (hd : Measurable d)
    (bounds : ∀ x, 0 ≤ d x ∧ d x ≤ M) :
    (∫ x, v.val x * d x ∂μ) ≤ ((n:ℝ)+1) * (∫ x, u.val x * d x ∂μ) +
      M * (∫ x, u.excess v n x ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((u.weighted hd bounds).const_mul _) ((u.int_excess v n).const_mul _)]
  apply integral_mono (v.weighted hd bounds)
    (((u.weighted hd bounds).const_mul _).add ((u.int_excess v n).const_mul _))
  intro x
  have e : v.val x - ((n:ℝ)+1) * u.val x ≤ u.excess v n x := le_max_left _ _
  have f : 0 ≤ u.excess v n x := le_max_right _ _
  have a := mul_le_mul_of_nonneg_right e (bounds x).1
  have b := mul_le_mul_of_nonneg_left (bounds x).2 f
  dsimp only [Pi.add_apply]
  linarith

theorem modulus (h : u.Dominates v) (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : X → ℝ, Measurable d → (∀ x, 0 ≤ d x ∧ d x ≤ M) →
      (∫ x, u.val x * d x ∂μ) < δ → (∫ x, v.val x * d x ∂μ) < ε := by
  have a := (u.excess_tendsto v h).const_mul M
  rw [mul_zero] at a
  obtain ⟨n, hn⟩ := (a.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))).exists
  refine ⟨(ε / 2) / ((n:ℝ)+1), by positivity, ?_⟩
  intro d hd bounds ht
  have e := (lt_div_iff₀ (show 0 < (n:ℝ)+1 by positivity)).mp ht
  exact (u.bound v n hd bounds).trans_lt (by linarith)

end Density
end Graviterra.Primary

#print axioms Graviterra.Primary.Density.positivity_iff
#print axioms Graviterra.Primary.Density.excess_tendsto
#print axioms Graviterra.Primary.Density.modulus

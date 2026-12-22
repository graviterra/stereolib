import TetraStereo.Gaussian.PrimaryEvents
import TetraStereo.Gaussian.PrimaryDensities

/-!
# Graviterra — the block weights on every central event

Extract measurable finite and generic densities from the common local law.
Restriction commutes with both the second differences and the countably
infinite residual mass. The conclusions include zero-measure events.
-/

noncomputable section
namespace Graviterra.Primary
open MeasureTheory Filter Topology

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

namespace Family
variable (F : Family X ι)

def w (p : ι) (k : ℕ) (x : X) := ((F.atPoint x).primary p).w k
def step (p : ι) (k : ℕ) (x : X) := ((F.atPoint x).primary p).step k
def atom (q : ι × ℕ) (x : X) := (F.atPoint x).weights.atom q.1 q.2
def residual (x : X) := (F.atPoint x).weights.generic

theorem measurable_step (p : ι) (k : ℕ) : Measurable (F.step p k) :=
  (F.meas p (k+1)).sub (F.meas p k)

theorem measurable_atom (q : ι × ℕ) : Measurable (F.atom q) :=
  measurable_const.mul ((F.measurable_step q.1 q.2).sub (F.measurable_step q.1 (q.2+1)))

theorem total (x : X) : HasSum (fun q => F.atom q x) (1 - F.residual x) := by
  have e := (F.atPoint x).weights.total_atoms
  rw [residual, ← eq_sub_of_add_eq' e]
  exact (F.atPoint x).weights.joint_series.hasSum

theorem partial_meas (s : Finset (ι × ℕ)) : Measurable (fun x => ∑ q ∈ s, F.atom q x) :=
  Finset.measurable_fun_sum s (fun q _ => F.measurable_atom q)

theorem partial_bound (s : Finset (ι × ℕ)) (x : X) : ‖∑ q ∈ s, F.atom q x‖ ≤ 1 := by
  have h (q : ι × ℕ) (_ : q ∈ s) : 0 ≤ F.atom q x := (F.atPoint x).weights.nonneg _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg h)]
  have e := (F.atPoint x).weights.joint_series.sum_le_tsum s
    (fun _ _ => (F.atPoint x).weights.nonneg _ _)
  rw [eq_sub_of_add_eq' (F.atPoint x).weights.total_atoms] at e
  exact e.trans (sub_le_self _ (F.atPoint x).weights.generic_nonneg)

theorem measurable_residual [Countable ι] : Measurable F.residual := by
  have e : Measurable (fun x => 1 - F.residual x) :=
    measurable_of_tendsto_metrizable' atTop F.partial_meas
      (tendsto_pi_nhds.mpr fun x => F.total x)
  simpa only [sub_sub_cancel] using (measurable_const (a := (1:ℝ))).sub e

variable [IsFiniteMeasure μ]

theorem int_w (p : ι) (k : ℕ) : Integrable (F.w p k) μ := by
  apply (integrable_const (1:ℝ)).mono' (F.meas p k).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (((F.atPoint x).primary p).nonneg k)]
    exact ((F.atPoint x).primary p).bound k

theorem int_step (p : ι) (k : ℕ) : Integrable (F.step p k) μ :=
  (F.int_w p (k+1)).sub (F.int_w p k)

def finiteDensity (μ : Measure X) [IsFiniteMeasure μ] (q : ι × ℕ) : Density μ where
  val := F.atom q
  meas := F.measurable_atom q
  int := ((F.int_step q.1 q.2).sub (F.int_step q.1 (q.2+1))).const_mul _
  nonneg x := (F.atPoint x).weights.nonneg _ _

def genericDensity [Countable ι] (μ : Measure X) [IsFiniteMeasure μ] : Density μ where
  val := F.residual
  meas := F.measurable_residual
  nonneg x := (F.atPoint x).weights.generic_nonneg
  int := by
    apply (integrable_const (1:ℝ)).mono' F.measurable_residual.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [residual, Real.norm_eq_abs, abs_of_nonneg (F.atPoint x).weights.generic_nonneg]
    exact sub_le_self _ (tsum_nonneg (F.atPoint x).weights.mass_nonneg)

theorem integrated_total [Countable ι] :
    HasSum (fun q => ∫ x, F.atom q x ∂μ) (∫ x, 1 - F.residual x ∂μ) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := atTop) (F := fun s x => ∑ q ∈ s, F.atom q x)
    (f := fun x => 1 - F.residual x) (fun _ => (1:ℝ))
    (Eventually.of_forall fun s => (F.partial_meas s).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall (F.partial_bound s))
    (integrable_const _) (Eventually.of_forall fun x => F.total x)
  apply h.congr'
  exact Eventually.of_forall fun s =>
    integral_finset_sum s (fun q _ => (F.finiteDensity μ q).int)

end Family

namespace Events
variable (E : Events μ ι) [IsFiniteMeasure μ] [Countable ι] {s : Set X}

theorem step_event (hs : MeasurableSet s) (p : ι) (k : ℕ) :
    (∫ x in s, E.family.step p k x ∂μ) =
      μ.real s * ((E.restricted s).primary p).step k := by
  change (∫ x in s, E.family.w p (k+1) x - E.family.w p k x ∂μ) = _
  rw [integral_sub (E.family.int_w p (k+1)).integrableOn (E.family.int_w p k).integrableOn]
  unfold Family.w
  rw [E.represents s hs, E.represents s hs, Profile.step, mul_sub]

theorem finite_event (hs : MeasurableSet s) (q : ι × ℕ) :
    (∫ x in s, E.family.atom q x ∂μ) =
      μ.real s * (E.restricted s).weights.atom q.1 q.2 := by
  change (∫ x in s, ((q.2:ℝ)+1) * (E.family.step q.1 q.2 x -
    E.family.step q.1 (q.2+1) x) ∂μ) = _
  rw [integral_const_mul, integral_sub (E.family.int_step q.1 q.2).integrableOn
    (E.family.int_step q.1 (q.2+1)).integrableOn, E.step_event hs, E.step_event hs]
  change _ = μ.real s * (((q.2:ℝ)+1) * (_ - _))
  ring

theorem generic_event (hs : MeasurableSet s) :
    (∫ x in s, E.family.residual x ∂μ) = μ.real s * (E.restricted s).weights.generic := by
  have h := E.family.integrated_total (μ := μ.restrict s)
  have t := (E.restricted s).weights.joint_series.hasSum.mul_left (μ.real s)
  have e := h.unique (t.congr_fun fun q => E.finite_event hs q)
  have i : Integrable E.family.residual μ := (E.family.genericDensity μ).int
  rw [integral_sub (integrable_const (1:ℝ)) i.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one] at e
  have a := (E.restricted s).weights.total_atoms
  rw [eq_sub_of_add_eq' a] at e
  linarith

end Events
end Graviterra.Primary

#print axioms Graviterra.Primary.Family.integrated_total
#print axioms Graviterra.Primary.Events.finite_event
#print axioms Graviterra.Primary.Events.generic_event

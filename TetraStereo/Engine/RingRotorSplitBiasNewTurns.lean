import TetraStereo.Engine.RingRotorSplitBiasNewChange
import TetraStereo.Engine.RingRotorSplitBiasNewDelay

/-! # Whole sets of turns on drifted paths below finite ranges -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x y c : ℝ}

theorem Process.drift_square (P : Process μ ℱ B) (k : ℝ) (hc : 0 < c) :
    ∀ᵐ ω ∂P.law k, Summable (fun i => (ranges atTime c ω i)^2) := by
  have h := P.canonical.restart hc
  have hm := measurableSet_tendsto_fun (l := atTop) (part_meas 1) (total_meas 1)
  have hh := P.drift_ae hc.le k (h.meas hm) (by
    filter_upwards [h.sums (Or.inl rfl)] with ω hw
    exact hw.tendsto_sum_nat)
  filter_upwards [hh] with ω hw
  have he := (hasSum_iff_tendsto_nat_of_nonneg
    (f := fun i => ((ranges atTime c ω i)^2)^1)
    (fun _ => pow_nonneg (sq_nonneg _) 1) _).mpr hw
  simpa only [pow_one] using he.summable

theorem Process.drift_valid (P : Process μ ℱ B) (k : ℝ) (hc : 0 < c) :
    ∀ᵐ ω ∂P.law k, Turns.Valid c (ranges atTime c ω) := by
  have h := P.canonical.restart hc
  have hm (i) := (measurable_pi_apply i).comp h.meas
  have hh := P.drift_ae hc.le k
    (measurableSet_lt (hm 0) (measurable_const (a := c)))
    ((h.valid hc).mono fun _ hw => hw.below)
  have hp (i : ℕ) := P.drift_ae hc.le k
    (measurableSet_lt (measurable_const (a := (0:ℝ))) (hm i))
    ((h.valid hc).mono fun _ hw => hw.positive i)
  have ho (i : ℕ) := P.drift_ae hc.le k
    (measurableSet_lt (hm (i+1)) (hm i))
    ((h.valid hc).mono fun _ hw => hw.ordered (Nat.lt_succ_self i))
  filter_upwards [hh,ae_all_iff.mpr hp,ae_all_iff.mpr ho,P.drift_square k hc] with ω hb hp' ho' hs
  have hpos : ∀ i, 0 < ranges atTime c ω i := hp'
  refine ⟨hb,hpos,strictAnti_nat_of_succ_lt ho',?_⟩
  simpa [Real.sqrt_sq (hpos _).le] using hs.tendsto_atTop_zero.sqrt

theorem Process.drift_enumeration (P : Process μ ℱ B) (k : ℝ) (hc : 0 < c) :
    ∀ᵐ ω ∂P.law k, range (ranges atTime c ω) = Extrema.turns (track atTime ω) 0 c := by
  filter_upwards [P.drift_path k,P.drift_valid k hc] with ω hw hv
  have ha (q : Turns.Level c) :
      Turns.observation (turnsSeen atTime) c ω q = (Extrema.turns (track atTime ω) (Turns.val q) c).ncard :=
    Switch.count_eq (Y := orientation atTime) (ω := ω) hw (fun _ _ => rfl)
      q.property.1 q.property.2
  refine (Turns.recover_range (B := {u | Extrema.Switch (track atTime ω) u}) hc ha
    (fun _ hu hv => hw.turns_finite hu hv.le) hv).trans ?_
  ext u
  exact ⟨fun h => ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.2.1,h.1.2⟩,h.2⟩⟩

assert_kernel_only Process.drift_square
assert_kernel_only Process.drift_enumeration
end TetraStereo.Engine.RingSaddle.Wiener

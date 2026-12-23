import TetraStereo.Engine.RingRotorSplitMarkedEval
import Mathlib.MeasureTheory.Function.Floor

/-! # A discrete count, the padded signed list, and the two mass integrals
At nonregular samples the statistic is total. Infinite lists receive count
zero, and a derivative tie receives the falling mark. -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology TopologicalSpace
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Response Classical
variable {b d : ℝ}

open Inverse
open scoped ENNReal

abbrev Packet := ℕ × (ℕ → ℝ × ℝ) × ℝ × ℝ

def countList (f : ℕ → ℝ × ℝ) : ℕ :=
  ⌊(∑' k, if (f k).2 = 0 then (0:ℝ≥0∞) else 1).toReal⌋₊

theorem countList_meas : Measurable countList := by
  apply Measurable.nat_floor
  apply Measurable.ennreal_toReal
  exact Measurable.ennreal_tsum fun k => Measurable.ite
    (measurableSet_eq_fun (measurable_pi_apply k).snd measurable_const)
      measurable_const measurable_const

theorem countList_eq {f : ℕ → ℝ × ℝ} {m : ℕ}
    (h : ∀ k, (f k).2 ≠ 0 ↔ k < m) : countList f = m := by
  unfold countList
  rw [tsum_eq_sum (s := Finset.range m)]
  · rw [Finset.sum_congr (s₂ := Finset.range m) (g := fun _ => (1:ℝ≥0∞)) rfl
      (fun k hk => if_neg ((h k).mpr (Finset.mem_range.mp hk)))]
    simp
  intro k hk
  exact if_pos (not_ne_iff.mp (mt (h k).mp (mt Finset.mem_range.mpr hk)))

def entry (K : Curve) (L d : ℝ) (r : ℝ) : ℝ × ℝ :=
  if r ≤ d then (r/L, if 0 < deriv (slope K) r then 1 else -1) else (0,0)

def packet (K : Curve) (L b d : ℝ) : Packet :=
  let f := fun k => entry K L (d*L) (pick (b*L) (d*L) (slope K) k)
  (countList f, f, ∫ t in b*L..d*L, signal false K t, ∫ t in b*L..d*L, signal true K t)

def limiting (A : Finset ℝ) (up : ℝ → Bool) : Packet :=
  (A.card,fun k => if h : k < A.card then
    let i := A.orderIsoOfFin rfl ⟨k,h⟩
    ((i:ℝ), if up i then 1 else -1)
    else (0,0), A.card, A.card)

theorem packet_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Ω → ℕ → ℝ}
    {a L : ℝ} {N : Option ℕ} (ha : 0 < a) (hn : covers 1 N)
    (hm : ∀ i, Measurable fun ω => S ω i) (hl : 0 < L) (hd : b ≤ d) :
    AEMeasurable (fun ω => packet (tail ha (S ω) 0 N) L b d) μ := by
  let K := fun ω => tail ha (S ω) 0 N
  have hf : AEMeasurable (fun ω k => entry (K ω) L (d*L)
      (pick (b*L) (d*L) (slope (K ω)) k)) μ := by
    apply aemeasurable_pi_lambda
    intro k
    have hp := pick_meas (μ := μ) (f := fun ω => slope (K ω))
      (mul_le_mul_of_nonneg_right hd hl.le) (Eventually.of_forall fun ω t _ =>
        ((regular ha (S ω) hn).2.analytic_slope t).continuousAt.continuousWithinAt)
      (fun t _ => slope_eval ha hn hm _ measurable_const) k
    let r := hp.mk _
    have hr : Measurable r := hp.measurable_mk
    have he : Measurable fun ω => entry (K ω) L (d*L) (r ω) :=
      Measurable.ite (measurableSet_le hr measurable_const)
        ((hr.div_const L).prodMk (Measurable.ite
          (measurableSet_lt measurable_const (velocity_eval ha hn hm _ hr))
          measurable_const measurable_const)) measurable_const
    apply he.aemeasurable.congr
    filter_upwards [hp.ae_eq_mk] with ω hw
    exact congrArg (entry (K ω) L (d*L)) hw.symm
  exact (countList_meas.comp_aemeasurable hf).prodMk (hf.prodMk
    ((mass_meas ha hn hm _ _ false).prodMk (mass_meas ha hn hm _ _ true)).aemeasurable)

assert_kernel_only countList_eq
assert_kernel_only packet_meas
end TetraStereo.Engine.RingSaddle.Profile.Block

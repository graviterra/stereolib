import TetraStereo.Gaussian.PrimarySpike
import TetraStereo.Gaussian.PrimaryRestrictions

/-!
# Graviterra — sharp two-point example for event reconstruction

At each positive length j the integrated error constant 8 j² is exact
for the numerical class of all event laws. Every measurable event is
tested. The base is fixed and consists of two equiprobable points. The
example does not assume that a specific operator model realizes all laws.
-/

noncomputable section
namespace Graviterra.Primary.Spike
open MeasureTheory Filter

def coin : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin where
  measure_univ := by
    simp only [coin,Measure.smul_apply,smul_eq_mul,Measure.add_apply,
      measure_univ,mul_add,mul_one,ENNReal.inv_two_add_inv_two]

theorem coin_integral (f : Bool → ℝ) :
    (∫ x, f x ∂coin) = (f true + f false) / 2 := by
  rw [coin,integral_smul_measure,integral_add_measure
    (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
    integral_dirac,integral_dirac,smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  ring

def single (p : Profile) : Law Unit where
  primary _ := p
  direct s k := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun _ _ _ => p.nonneg k)).trans
    simpa using p.bound k

def pair (p q : Profile) : Family Bool Unit where
  atPoint b := single (cond b p q)
  meas _ _ := measurable_of_finite _

theorem swap_bound {p q : Profile} {n : ℕ} {ε : ℝ}
    (test : |p.w n - q.w n| ≤ 2*n*ε) (s : Set Bool) (hs : MeasurableSet s) :
    |(((pair p q).events coin).kernel () n).real s -
      (((pair q p).events coin).kernel () n).real s| ≤ n*ε := by
  rw [show ((pair p q).events coin).kernel () n = (pair p q).measure coin () n from rfl,
    show ((pair q p).events coin).kernel () n = (pair q p).measure coin () n from rfl,
    Family.measure_real _ _ _ _ hs,Family.measure_real _ _ _ _ hs,
    ← integral_indicator hs,← integral_indicator hs,coin_integral,coin_integral]
  obtain ⟨lo,hi⟩ := abs_le.mp test
  by_cases b : true ∈ s <;> by_cases c : false ∈ s <;>
    simp [Set.indicator,b,c,Family.w,pair,single,abs_le] <;> first | linarith | constructor <;> linarith

theorem swap_integral (p q : Profile) (k : ℕ) :
    (∫ x, |((pair p q).events coin).family.atom ((),k) x -
      ((pair q p).events coin).family.atom ((),k) x| ∂coin) =
      |p.weight k - q.weight k| := by
  have eq : (fun x => |((pair p q).events coin).family.atom ((),k) x -
      ((pair q p).events coin).family.atom ((),k) x|) =ᵐ[coin]
      (fun x => |(pair p q).atom ((),k) x - (pair q p).atom ((),k) x|) := by
    filter_upwards [(pair p q).recover coin,(pair q p).recover coin] with x hx hy
    simp only [Family.atom,hx,hy]
  rw [integral_congr_ae eq,coin_integral]
  change (|p.weight k - q.weight k| + |q.weight k - p.weight k|)/2 = _
  rw [abs_sub_comm (q.weight k)]
  ring

theorem sharp (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ E F : Events coin Unit,
        (∀ n s, MeasurableSet s →
          |(E.kernel () n).real s - (F.kernel () n).real s| ≤ (n:ℝ)*ε) ∧
        (∫ x, |E.family.atom ((),k) x - F.family.atom ((),k) x| ∂coin) =
          8*((k:ℝ)+1)^2 * ε := by
  refine ⟨radius k,radius_pos k,?_⟩
  intro ε pos small
  let p := peak k pos.le small
  obtain ⟨h,e⟩ := extreme k pos.le small
  refine ⟨(pair p ground).events coin,(pair ground p).events coin,
    fun n => swap_bound (h n),?_⟩
  rw [swap_integral,show p.weight k - ground.weight k = _ from e,abs_of_nonneg (by positivity)]

end Graviterra.Primary.Spike

#print axioms Graviterra.Primary.Spike.swap_bound
#print axioms Graviterra.Primary.Spike.swap_integral
#print axioms Graviterra.Primary.Spike.sharp

import TetraStereo.Engine.RingRotorSplitBiasNewLGains
import Mathlib.Probability.Independence.InfinitePi

/-! # Splitting a single infinite fair stream at a fixed index -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

abbrev Bits := ℕ → Bool

def coin : Measure Bool :=
  (1/2:ℝ≥0∞) • Measure.dirac true + (1/2:ℝ≥0∞) • Measure.dirac false

instance coin_prob : IsProbabilityMeasure coin where
  measure_univ := by simp [coin, -one_div, ENNReal.add_halves]

theorem coin_mass (b : Bool) : coin {b} = 1/2 := by
  cases b <;> simp [coin]

def stream : Measure Bits := Measure.infinitePi fun _ => coin

instance stream_prob : IsProbabilityMeasure stream := by
  unfold stream
  infer_instance

def take (n : ℕ) (w : Bits) : Fin n → Bool := fun i => w i
def drop (n : ℕ) (w : Bits) : Bits := fun i => w (n+i)

@[fun_prop] theorem take_meas (n : ℕ) : Measurable (take n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

@[fun_prop] theorem drop_meas (n : ℕ) : Measurable (drop n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (n+i)

def words (n : ℕ) : Measure (Fin n → Bool) := Measure.pi fun _ => coin

theorem word_mass (v : Fin n → Bool) : words n {v} = ENNReal.ofReal (1 / 2^n) := by
  simp [words,Measure.pi_singleton,coin_mass,ENNReal.inv_pow,ENNReal.ofReal_pow]

theorem split_stream (n : ℕ) :
    MeasurePreserving (fun w => (take n w,drop n w)) stream ((words n).prod stream) := by
  let X (i : ℕ) (w : Bits) := w i
  have mX (i) : Measurable (X i) := measurable_pi_apply i
  have hX (i : ℕ) : stream.map (X i) = coin := Measure.infinitePi_map_eval (fun _ => coin) i
  have h : iIndepFun X stream := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map mX, show (fun w i => X i w) = id from rfl,
      Measure.map_id]
    simp only [hX]
    rfl
  have hd : Disjoint (Iio n) (Ici n) := disjoint_left.mpr fun _ h₁ h₂ => not_le.mpr (mem_Iio.mp h₁) (mem_Ici.mp h₂)
  have hh := indep_iSup_of_disjoint (fun i => (mX i).comap_le) h.iIndep hd
  have hI : IndepFun (take n) (drop n) stream := by
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hh ?_) ?_
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      exact iSup_le fun i => (le_iSup₂_of_le
        i.val (show i.val ∈ Iio n from i.isLt) (by rw [MeasurableSpace.comap_comp]; exact le_rfl))
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      exact iSup_le fun i => (le_iSup₂_of_le
        (n+i) (show n+i ∈ Ici n from Nat.le_add_right n i) (by rw [MeasurableSpace.comap_comp]; exact le_rfl))
  refine ⟨by fun_prop,?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (take_meas n).aemeasurable
    (drop_meas n).aemeasurable).mp hI]
  have ht : stream.map (take n) = words n := by
    have e := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (mX i.val).aemeasurable)).mp
      (h.precomp Fin.val_injective)
    simp only [hX] at e
    exact e
  have hm : Function.Injective (fun i : ℕ => n+i) := fun _ _ he => Nat.add_left_cancel he
  have e := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i : ℕ => mX (n+i))).mp
    (h.precomp hm)
  simp only [hX] at e
  rw [ht,show stream.map (drop n) = stream from e]

assert_kernel_only split_stream
assert_kernel_only word_mass
end TetraStereo.Engine.RingSaddle.Lattice.Walk

import TetraStereo.Engine.RingRotorSplitStorageErase
import Mathlib.MeasureTheory.Group.Prod

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} (S : Schedule ι) (E : Finset ℕ)

abbrev Draw (ι : Type*) (E : Finset ℕ) := E → ι → ℝ

def expand (v : Draw ι E) (n : ℕ) : ι → ℝ := if h : n ∈ E then v ⟨n,h⟩ else 0

def add (x : Record ι × Draw ι E) := x.1 + expand E x.2

lemma add_meas : Measurable (add (ι := ι) E) := by
  refine measurable_pi_lambda _ fun n => ?_
  simp only [add,Pi.add_apply,expand]
  split <;> fun_prop

def corrupt (μ : Measure (Record ι)) (τ : Measure (Draw ι E)) := (μ.prod τ).map (add E)

lemma expanded (q : Record ι) (v : Draw ι E) :
    add E (q,v) = add E (erase E q,(fun j : E => q j) + v) := by
  funext n i
  by_cases h : n ∈ E <;> simp [add,expand,erase,h]

theorem replace_noise [Fintype ι] (μ : Measure (Record ι)) [SFinite μ]
    (τ : Measure (Draw ι E)) [IsProbabilityMeasure τ] (hτ : Class τ volume) :
    Class (corrupt E μ τ) (corrupt E (μ.map (erase E)) τ) := by
  have he := Measure.map_prod_map μ τ (erase_meas E) measurable_id
  rw [Measure.map_id] at he
  unfold corrupt
  rw [he,Measure.map_map (add_meas E) ((erase_meas E).prodMap measurable_id)]
  apply Class.mix _ _ (add_meas E) ((add_meas E).comp ((erase_meas E).prodMap measurable_id))
  intro q
  let R := fun j : E => q j
  have hR : Measurable (R + ·) := by fun_prop
  have h := hτ.push hR
  rw [show (volume : Measure (Draw ι E)).map (R + ·) = volume from
    Measure.IsAddLeftInvariant.map_add_left_eq_self _] at h
  let g := fun v => add E (erase E q,v)
  have hg : Measurable g := (add_meas E).comp (measurable_const.prodMk measurable_id)
  have hc := (h.via hτ.swap).push hg
  rw [Measure.map_map hg hR] at hc
  have h₁ : (fun v => add E (q,v)) = g ∘ (R + ·) := funext (expanded E q)
  rw [h₁]
  exact hc

lemma clean [Countable ι] (μ : Measure (Record ι)) (τ : Measure (Draw ι E))
    [IsProbabilityMeasure τ] :
    ReadLaw.Input (add E) (erase E) τ (μ.map (erase E)) ((μ.map (erase E)).prod τ) := by
  refine ⟨.rfl,.rfl,?_⟩
  have h₁ : ∀ᵐ q ∂μ.map (erase E), erase E q = q := by
    apply (ae_map_iff (erase_meas E).aemeasurable
      (measurableSet_eq_fun (erase_meas E) measurable_id)).mpr
    filter_upwards with q
    funext n
    by_cases h : n ∈ E <;> simp [erase,h]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁] with x hx
  change erase E (add E x) = x.1
  refine Eq.trans ?_ hx
  funext n
  by_cases h : n ∈ E <;> simp [add,expand,erase,h]

theorem readout [Fintype ι] (μ ν : Measure (Record ι)) [SFinite μ] [SFinite ν]
    (τ : Measure (Draw ι E)) [IsProbabilityMeasure τ] (hτ : Class τ volume) :
    (corrupt E μ τ ≪ corrupt E ν τ ↔ μ.map (erase E) ≪ ν.map (erase E)) ∧
    (corrupt E μ τ ⟂ₘ corrupt E ν τ ↔ μ.map (erase E) ⟂ₘ ν.map (erase E)) := by
  obtain ⟨h₁,h₂⟩ := replace_noise E μ τ hτ
  obtain ⟨h₃,h₄⟩ := replace_noise E ν τ hτ
  rw [← ReadLaw.ac_iff (add_meas E) (erase_meas E) (clean E μ τ) (clean E ν τ),
    ← ReadLaw.singular_iff (add_meas E) (erase_meas E) (clean E μ τ) (clean E ν τ)]
  exact ⟨⟨fun h => h₂.trans (h.trans h₃),fun h => h₁.trans (h.trans h₄)⟩,
    ⟨fun h => h.mono_ac h₂ h₄,fun h => h.mono_ac h₁ h₃⟩⟩

assert_kernel_only replace_noise
assert_kernel_only readout
end TetraStereo.Engine.RingSaddle.Split.Storage

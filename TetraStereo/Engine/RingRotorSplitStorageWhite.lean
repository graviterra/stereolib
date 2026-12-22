import TetraStereo.Engine.RingRotorSplitPopulation

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {J : Type*}

def Class {X : Type*} [MeasurableSpace X] (μ ν : Measure X) := μ ≪ ν ∧ ν ≪ μ

namespace Class
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ ν κ : Measure X}

lemma self (μ : Measure X) : Class μ μ := ⟨.rfl,.rfl⟩

lemma swap (h : Class μ ν) : Class ν μ := ⟨h.2,h.1⟩

lemma via (h : Class μ ν) (g : Class ν κ) : Class μ κ :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

lemma push (h : Class μ ν) {f : X → Y} (hf : Measurable f) : Class (μ.map f) (ν.map f) :=
  ⟨h.1.map hf,h.2.map hf⟩

lemma mix (π : Measure X) [SFinite π] (τ : Measure Y) [IsProbabilityMeasure τ]
    {f g : X × Y → Z} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, Class (τ.map (fun y => f (x,y))) (τ.map (fun y => g (x,y)))) :
    Class ((π.prod τ).map f) ((π.prod τ).map g) := by
  have ht := ReadLaw.substitute π (H := id) hf measurable_id hg h
  rw [Measure.map_id] at ht
  exact ht
end Class

def refresh (P : J → Prop) [DecidablePred P] (w : (J → ℝ) × (J → ℝ)) (i : J) :=
  if P i then w.1 i else w.2 i

lemma refresh_meas (P : J → Prop) [DecidablePred P] : Measurable (refresh P) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold refresh
  split <;> fun_prop

lemma redraw (P : J → Prop) [DecidablePred P] :
    ((white J).prod (white J)).map (refresh P) = white J := by
  apply Measure.eq_infinitePi
  intro s t ht
  have he : (refresh P) ⁻¹' (Set.pi s t) =
      (Set.pi (s.filter P) t) ×ˢ (Set.pi (s.filter (fun i => ¬ P i)) t) := by
    ext w
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,Finset.mem_coe,Finset.mem_filter,refresh]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [hi.2] using h i hi.1,
        fun i hi => by simpa [hi.2] using h i hi.1⟩
    · rintro ⟨ha,hb⟩ i hi
      split
      · exact ha _ ⟨hi,by assumption⟩
      · exact hb _ ⟨hi,by assumption⟩
  rw [Measure.map_apply (refresh_meas P) (.pi s.countable_toSet fun i _ => ht i),
    he,Measure.prod_prod,Measure.infinitePi_pi _ (fun i _ => ht i),
    Measure.infinitePi_pi _ (fun i _ => ht i),Finset.prod_filter_mul_prod_filter_not]

abbrev normal : Measure ℝ := gaussianReal 0 1

lemma affine (a b : ℝ) (hb : b ≠ 0) :
    Class (normal.map (fun x => a + b*x)) normal := by
  change Class (normal.map ((a + ·) ∘ (b * ·))) normal
  unfold normal
  rw [← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  have hv : (⟨b ^ 2, sq_nonneg _⟩ : NNReal) * 1 ≠ 0 := by
    rw [mul_one]
    intro hh
    exact pow_ne_zero 2 hb (congrArg (fun x : NNReal => (x : ℝ)) hh)
  exact ⟨(gaussianReal_absolutelyContinuous _ hv).trans
      (gaussianReal_absolutelyContinuous' _ one_ne_zero),
    (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' _ hv)⟩

assert_kernel_only redraw
assert_kernel_only affine
end TetraStereo.Engine.RingSaddle.Split.Storage

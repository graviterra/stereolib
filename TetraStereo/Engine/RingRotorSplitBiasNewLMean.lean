import TetraStereo.Engine.RingRotorSplitBiasNewLLaw

/-! # A calculus of finite expectations for independent extensions -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

def Mean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = a

namespace Mean
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f g : X → ℝ} {F : Y → ℝ} {a b : ℝ}

theorem transfer (h : Mean μ f a) (hf : ∀ x, f x = g x) (hb : a = b) : Mean μ g b := by
  rwa [← funext hf,← hb]

theorem push (h : Mean μ f a) {T : X → Y} (ht : Measurable T) (hm : Measurable F)
    (hf : ∀ x, f x = F (T x)) (hb : a = b) : Mean (μ.map T) F b := by
  rw [Mean,integrable_map_measure hm.aestronglyMeasurable ht.aemeasurable,
    integral_map ht.aemeasurable hm.aestronglyMeasurable]
  exact h.transfer hf hb

theorem add (h : Mean μ f a) (k : Mean μ g b) : Mean μ (fun x => f x+g x) (a+b) :=
  ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2]⟩

theorem sub (h : Mean μ f a) (k : Mean μ g b) : Mean μ (fun x => f x-g x) (a-b) :=
  ⟨h.1.sub k.1,by rw [integral_sub h.1 k.1,h.2,k.2]⟩

theorem scale (h : Mean μ f a) (c : ℝ) : Mean μ (fun x => c*f x) (c*a) :=
  ⟨h.1.const_mul c,by rw [integral_const_mul,h.2]⟩

theorem const (μ : Measure X) [IsProbabilityMeasure μ] (c : ℝ) : Mean μ (fun _ => c) c :=
  ⟨integrable_const _,by simp⟩

theorem pair [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Mean μ f a) (k : Mean ν F b) :
    Mean (μ.prod ν) (fun x => f x.1 * F x.2) (a*b) :=
  ⟨h.1.mul_prod k.1,by rw [integral_prod_mul f F,h.2,k.2]⟩

theorem left [IsProbabilityMeasure μ] (h : Mean μ f a)
    (ν : Measure Y) [IsProbabilityMeasure ν] : Mean (μ.prod ν) (fun x => f x.1) a :=
  (h.pair (const ν 1)).transfer (fun _ => mul_one _) (mul_one _)

theorem right (μ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Mean ν F b) : Mean (μ.prod ν) (fun x => F x.2) b :=
  ((const μ 1).pair h).transfer (fun _ => one_mul _) (one_mul _)

end Mean

assert_kernel_only Mean.push
assert_kernel_only Mean.pair
end TetraStereo.Engine.RingSaddle.Lattice.Walk

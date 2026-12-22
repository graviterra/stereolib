import TetraStereo.Engine.RingRotorSplitStorageCriteria

/-! # Matching arbitrary conull sets under finitely many independent replacements -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {X V J : Type*} [MeasurableSpace X] [MeasurableSpace V]

/-- For every pair of conull sets there is a related pair of points.
No measurable selection or positive probability of exact equality is needed. -/
def Match (μ : Measure X) (R : X → X → Prop) : Prop :=
  ∀ P Q : X → Prop, (∀ᵐ x ∂μ, P x) → (∀ᵐ y ∂μ, Q y) → ∃ x y, P x ∧ Q y ∧ R x y

lemma splice (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure V)
    [IsProbabilityMeasure ν] (row : J → X → V) (put : J → X × V → X)
    (hm : ∀ j, Measurable (put j))
    (hr : ∀ j, (μ.prod ν).map (put j) = μ)
    (h₁ : ∀ j x z, row j (put j (x,z)) = z)
    (h₂ : ∀ i j, i ≠ j → ∀ x z, row i (put j (x,z)) = row i x)
    (s : Finset J) (R : J → V → V → Prop)
    (h : ∀ j ∈ s, Match ν (R j)) :
    Match μ (fun x y => (∀ j ∈ s, R j (row j x) (row j y)) ∧
      ∀ j ∉ s, row j x = row j y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro P Q hP hQ
    obtain ⟨x,hx,hy⟩ := (hP.and hQ).exists
    exact ⟨x,x,hx,hy,by simp⟩
  | @insert j s hj ih =>
    intro P Q hP hQ
    have ha (A : X → Prop) (hA : ∀ᵐ x ∂μ, A x) :
        ∀ᵐ x ∂μ, ∀ᵐ z ∂ν, A (put j (x,z)) := by
      rw [← hr j] at hA
      exact Measure.ae_ae_of_ae_prod (ae_of_ae_map (hm j).aemeasurable hA)
    obtain ⟨x,y,hx,hy,hs,he⟩ := ih
      (fun i hi => h i (Finset.mem_insert_of_mem hi)) _ _ (ha P hP) (ha Q hQ)
    obtain ⟨u,v,hu,hv,hR⟩ := h j (Finset.mem_insert_self _ _) _ _ hx hy
    refine ⟨put j (x,u),put j (y,v),hu,hv,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hh
      · rwa [h₁,h₁]
      · have hn : i ≠ j := by rintro rfl; contradiction
        rw [h₂ i j hn,h₂ i j hn]
        exact hs i hh
    · intro i hi
      simp only [Finset.mem_insert,not_or] at hi
      rw [h₂ i j hi.1,h₂ i j hi.1]
      exact he i hi.2

lemma resample (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure V)
    [IsProbabilityMeasure ν] (row : X → V) (put : X × V → X)
    (hr : μ.map row = ν) (hm : Measurable row) (hp : Measurable put)
    (h : (μ.prod μ).map (fun x => put (x.1,row x.2)) = μ) :
    (μ.prod ν).map put = μ := by
  have h' := Measure.map_prod_map μ μ (measurable_id (α := X)) hm
  rw [Measure.map_id,hr] at h'
  rw [h',Measure.map_map hp (measurable_id.prodMap hm)]
  exact h

assert_kernel_only splice
assert_kernel_only resample
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage

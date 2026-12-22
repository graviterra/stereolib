import TetraStereo.Engine.RingRotorSplitStorageSelect

/-! # Conull transfer under finitely many independent row transformations -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {X V J : Type*} [MeasurableSpace X] [MeasurableSpace V]

def Admissible (ν : Measure V) (U : Set V) (f : V → V) :=
  MeasurableSet U ∧ Measurable f ∧
    ∀ P : V → Prop, (∀ᵐ z ∂ν, P z) → ∀ᵐ z ∂ν, z ∈ U → P (f z)

lemma transfer_one (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure V)
    [IsProbabilityMeasure ν] {row : X → V} {put : X × V → X}
    (h₀ : Measurable row) (hm : Measurable put) (hr : (μ.prod ν).map put = μ)
    (h₁ : ∀ x z, row (put (x,z)) = z)
    (h₂ : ∀ x u v, put (put (x,u),v) = put (x,v))
    {U : Set V} {f : V → V} (h : Admissible ν U f)
    {P : X → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, row x ∈ U → P (put (x,f (row x))) := by
  obtain ⟨A,hA,hma,hμ⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let B := (row ⁻¹' U)ᶜ ∪ (fun x => put (x,f (row x))) ⁻¹' Aᶜ
  have hB : MeasurableSet B :=
    (h₀ h.1).compl.union ((hm.comp (measurable_id.prodMk (h.2.1.comp h₀))) hma.compl)
  have hb : ∀ᵐ x ∂μ, x ∈ B := by
    rw [← hr]
    apply (ae_map_iff (p := fun x => x ∈ B) hm.aemeasurable hB).mpr
    apply (Measure.ae_prod_iff_ae_ae (p := fun y => put y ∈ B) (hm hB)).mpr
    have h' : ∀ᵐ x ∂μ, x ∉ A := by simpa [ae_iff] using hμ
    rw [← hr] at h'
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_of_ae_map hm.aemeasurable h')] with x hx
    filter_upwards [h.2.2 _ hx] with z hz
    simp only [B,mem_union,mem_compl_iff,mem_preimage,h₁,h₂]
    exact or_iff_not_imp_left.mpr fun hh => hz (not_not.mp hh)
  filter_upwards [hb] with x hx hu
  exact of_not_not fun hn => (hx.resolve_left (not_not.mpr hu)) (hA hn)

lemma transfer_many (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure V)
    [IsProbabilityMeasure ν] (row : J → X → V) (put : J → X × V → X)
    (h₀ : ∀ i, Measurable (row i)) (hm : ∀ j, Measurable (put j))
    (hr : ∀ j, (μ.prod ν).map (put j) = μ)
    (h₁ : ∀ j x z, row j (put j (x,z)) = z)
    (h₂ : ∀ i j, i ≠ j → ∀ x z, row i (put j (x,z)) = row i x)
    (h₃ : ∀ i x u v, put i (put i (x,u),v) = put i (x,v))
    (s : Finset J) (U : J → Set V) (f : J → V → V)
    (h : ∀ j ∈ s, Admissible ν (U j) (f j))
    {P : X → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, (∀ j ∈ s, row j x ∈ U j) →
      ∃ y, P y ∧ (∀ j ∈ s, row j y = f j (row j x)) ∧
        ∀ j ∉ s, row j x = row j y := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => exact hp.mono fun x hx _ => ⟨x,hx,by simp⟩
  | @insert i s hi ih =>
    have he := transfer_one μ ν (h₀ i) (hm i) (hr i) (h₁ i) (h₃ i)
      (h i (Finset.mem_insert_self _ _)) hp
    filter_upwards [ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) he] with x hx hu
    obtain ⟨y,hy,hf,hg⟩ := hx fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have hi' := hg i hi
    refine ⟨put i (y,f i (row i y)),hy (hi' ▸ hu i (Finset.mem_insert_self _ _)),?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h'
      · rw [h₁,hi']
      · rw [h₂ j i (by rintro rfl; contradiction)]
        exact hf _ h'
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      rw [h₂ j i hj.1]
      exact hg _ hj.2

assert_kernel_only transfer_one
assert_kernel_only transfer_many

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage

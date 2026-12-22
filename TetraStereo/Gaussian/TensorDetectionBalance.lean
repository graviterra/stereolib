import TetraStereo.Gaussian.TensorDetectionMixture

/-!
# Graviterra — a dependence gives two probability laws

Normalize the positive and negative parts of a signed relation with
zero total. The two supports are disjoint and their combined size is
bounded by the number of points in the relation. A uniqueness theorem
at the preceding order will force both sizes to saturate this bound.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law
open MeasureTheory Filter
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {J : Type v} [Fintype J]

theorem balance (p : J → Ω) (inj : Function.Injective p) (w : J → ℝ)
    (nz : ∃ i, w i ≠ 0) (zero : ∑ i, w i = 0) :
    ∃ (μ ν : Measure Ω) (s t : Finset Ω), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂μ, x ∈ s) ∧ (∀ᵐ x ∂ν, x ∈ t) ∧ Disjoint s t ∧ μ ≠ ν ∧
      s.card + t.card ≤ Fintype.card J ∧
      (∀ x, x ∈ s ∨ x ∈ t ↔ ∃ j, p j = x) ∧
      ∀ f : Ω → ℝ, (∑ j, w j * f (p j)) = 0 → (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
  classical
  let s := Finset.univ.filter (fun i => 0 < w i)
  have hp : ∀ i ∈ s, 0 < w i := fun i hi => (Finset.mem_filter.mp hi).2
  have hn : ∀ i ∈ sᶜ, 0 ≤ -w i := by
    intro i hi
    apply neg_nonneg.mpr
    exact le_of_not_gt fun h => Finset.mem_compl.mp hi
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
  have n : s.Nonempty := by
    by_contra bad
    have hw (i : J) (_ : i ∈ Finset.univ) : w i ≤ 0 :=
      le_of_not_gt fun h => bad ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩
    obtain ⟨i,hi⟩ := nz
    exact hi ((Finset.sum_eq_zero_iff_of_nonpos hw).mp zero i (Finset.mem_univ i))
  let c := ∑ i ∈ s, w i
  have nc : 0 < c := Finset.sum_pos hp n
  have sym (f : J → ℝ) (z : ∑ i, f i = 0) :
      ∑ i ∈ s, f i = ∑ i ∈ sᶜ, -f i := by
    rw [Finset.sum_neg_distrib,← add_eq_zero_iff_eq_neg,Finset.sum_add_sum_compl,z]
  let μ := mix p s w c
  let ν := mix p sᶜ (fun i => -w i) c
  have ha : ∀ᵐ x ∂μ, x ∈ s.image p := mix_support p s w c
  have hb : ∀ᵐ x ∂ν, x ∈ sᶜ.image p := mix_support p sᶜ _ c
  have dis : Disjoint (s.image p) (sᶜ.image p) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hy
    exact Finset.mem_compl.mp hj ((inj e).symm ▸ hi)
  haveI : IsProbabilityMeasure μ := mix_prob p nc (fun i hi => (hp i hi).le) rfl
  haveI : IsProbabilityMeasure ν := mix_prob p nc hn (sym w zero).symm
  refine ⟨μ,ν,_,_,inferInstance,inferInstance,ha,hb,dis,?_,?_,?_,?_⟩
  · intro eq
    rw [← eq] at hb
    obtain ⟨x,hx,hy⟩ := (ha.and hb).exists
    exact Finset.disjoint_left.mp dis hx hy
  · exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq
      (Finset.card_add_card_compl s)
  · intro x
    rw [← Finset.mem_union,← Finset.image_union,
      show s ∪ sᶜ = Finset.univ from sup_compl_eq_top]
    simp
  intro f z
  change (∫ x, f x ∂mix p s w c) = ∫ x, f x ∂mix p sᶜ (fun i => -w i) c
  rw [mix_int p nc (fun i hi => (hp i hi).le),mix_int p nc hn,sym _ z]
  simp only [neg_mul]

end Graviterra.TensorDetection.Law

#print axioms Graviterra.TensorDetection.Law.balance

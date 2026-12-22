import TetraStereo.Engine.RingRotorSplitStorageCell

/-! # Bounded reporting errors at finite weighted width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [OpensMeasurableSpace Y]

/-- Use Lusin separation on full-measure images. This avoids assuming that
a projection of the open-cell feasibility condition is Borel. -/
lemma separate {μ : Measure X} {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    {p q : X → Prop} (hp : ∀ᵐ x ∂μ, p x) (hq : ∀ᵐ x ∂μ, q x)
    (hd : ∀ x y, p x → q y → f x ≠ g y) :
    μ.map f ⟂ₘ μ.map g := by
  obtain ⟨s,hs,hms,h₁⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  obtain ⟨t,ht,hmt,h₂⟩ := exists_measurable_superset_of_null (ae_iff.mp hq)
  have he : Disjoint (g '' tᶜ) (f '' sᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨y,hy,rfl⟩ ⟨x,hx,hxy⟩
    exact hd x y (Classical.byContradiction fun h => hx (hs h)) (Classical.byContradiction fun h => hy (ht h)) hxy
  obtain ⟨U,hU,hV,hm⟩ := (hmt.compl.analyticSet_image hg).measurablySeparable
    (hms.compl.analyticSet_image hf) he
  refine ⟨U,hm,?_,?_⟩
  · rw [Measure.map_apply hf hm]
    apply measure_mono_null _ h₁
    exact fun x hx => Classical.byContradiction fun hn => Set.disjoint_left.mp hV ⟨x,hn,rfl⟩ hx
  · rw [Measure.map_apply hg hm.compl]
    apply measure_mono_null _ h₂
    exact fun y hy => Classical.byContradiction fun hn => hy (hU ⟨y,hn,rfl⟩)

variable {ι : Type*} [Fintype ι] {S : Schedule ι}

lemma Cells.agree (A : Cells S) (B : Budget S) {q p r : Record ι}
    (hq : B.Fits q r) (hp : B.Fits p r) (hq' : A.admissible q r) (hp' : A.admissible p r)
    {x y : ι → ℝ} (he : x + (∑' j, correction S q r j) = y + (∑' j, correction S p r j)) :
    y - x ∈ A.differences := by
  have hd : y - x = (∑' j, correction S q r j) - (∑' j, correction S p r j) := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact he.symm.trans (add_comm _ _)
  have ht := ((B.series hq).hasSum.sub (B.series hp).hasSum).tendsto_sum_nat
  rw [hd]
  refine A.absorb B.drift (d := correction S q r - correction S p r) (fun j => ?_) ht
  exact ⟨r j,q j,p j,hq' j,hp' j,by simp [correction]⟩

assert_kernel_only separate
assert_kernel_only Cells.agree
end TetraStereo.Engine.RingSaddle.Split.Storage

import TetraStereo.Engine.RingRotorSplitMatrixLaw
import TetraStereo.Engine.RingRotorSplitArcProject

/-! # Decoding the exact observable subspace for an arbitrary matrix scheme -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ι : Type*} [Fintype ι] (S : Model ι) (x y : Phase ι) (q : Record ι)
open GaussianBound
open scoped InnerProductSpace

abbrev visible := (Ridge.K S.row)ᗮ

def kept := S.visible.orthogonalProjection (S.u x)

theorem kept_iff :
    (S.law x ≪ S.law y ↔ S.kept x = S.kept y) ∧
    (S.law x ⟂ₘ S.law y ↔ S.kept x ≠ S.kept y) := by
  have he : S.kept x = S.kept y ↔ Summable (fun j => ⟪S.row j, S.u x - S.u y⟫_ℝ ^ 2) := by
    rw [kept,kept,← sub_eq_zero,← map_sub,Submodule.orthogonalProjection_eq_zero_iff,
      visible,Submodule.orthogonal_orthogonal,Ridge.range_iff]
  rw [ne_eq,he]
  exact S.classification x y

theorem universal_decoder :
    ∃ D : Record ι → S.visible, Measurable D ∧
      ∀ᵐ w ∂white (ι × ℕ), ∀ x, D (S.positions x w) = S.kept x := by
  let j := fun t : ι × ℕ => (t.1,t.2+1)
  have hj : Function.Injective j := by
    rintro ⟨i,n⟩ ⟨i',n'⟩ h
    simpa [j] using h
  obtain ⟨d,hm,hd⟩ := Ridge.project S.row j hj
  refine ⟨d ∘ S.read S.reference,hm.comp (S.measurable_read _),?_⟩
  filter_upwards [hd] with w hw z
  exact hw (S.u z) _ fun t => S.read_tail z w t.1 t.2

theorem law_decoder :
    ∃ D : Record ι → S.visible, Measurable D ∧ ∀ x, ∀ᵐ q ∂S.law x, D q = S.kept x := by
  obtain ⟨D,hD,h⟩ := S.universal_decoder
  exact ⟨D,hD,fun z =>
    (ae_map_iff (S.measurable_positions z).aemeasurable
      (measurableSet_eq_fun hD measurable_const)).mpr (h.mono fun _ hw => hw z)⟩

def sectionMap (z : S.visible) := S.source z

lemma measurable_section : Measurable S.sectionMap := S.measurable_source.comp measurable_subtype_coe

lemma kept_section (z : S.visible) : S.kept (S.sectionMap z) = z := by
  rw [kept,sectionMap,u_source,Submodule.orthogonalProjection_mem_subspace_eq_self]

theorem recoverable_iff {Y : Type*} [MeasurableSpace Y] {f : Phase ι → Y} (hf : Measurable f) :
    (∃ D : Record ι → Y, Measurable D ∧ ∀ x, ∀ᵐ q ∂S.law x, D q = f x) ↔
      ∀ x y, S.kept x = S.kept y → f x = f y := by
  constructor
  · rintro ⟨D,_,h⟩ u v he
    have hv := (h v).filter_mono (((S.kept_iff u v).1.mpr he).ae_le)
    obtain ⟨_,ha,hb⟩ := ((h u).and hv).exists
    exact ha.symm.trans hb
  · intro h
    obtain ⟨D,hD,hd⟩ := S.law_decoder
    refine ⟨f ∘ S.sectionMap ∘ D,hf.comp (S.measurable_section.comp hD),fun z => ?_⟩
    filter_upwards [hd z] with r hr
    simp only [Function.comp_apply,hr]
    exact h _ _ (S.kept_section _)

assert_kernel_only kept_iff
assert_kernel_only universal_decoder
assert_kernel_only recoverable_iff
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

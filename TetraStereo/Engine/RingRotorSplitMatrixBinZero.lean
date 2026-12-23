import TetraStereo.Engine.RingRotorSplitBiasNewRDisplay
import TetraStereo.Engine.RingRotorSplitMatrixBinCount

/-! # The selected first zero is Borel also in both variable endpoints -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral Profile.Block TopologicalSpace
open Launch (Bath)
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
local instance displayMatrixZeroMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance displayMatrixZeroBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem firstZero_lt (l r u : ℝ) (g : C(ℝ,ℝ)) :
    firstZero l r g < u ↔ r < u ∨ ∃ a b : ℚ, l < a ∧ (b:ℝ) < min r u ∧
      0 < Mesh.roots g a b := by
  have hb : BddBelow (insert r {t | t ∈ Ioo l r ∧ g t = 0}) := by
    refine ⟨min l r,?_⟩
    rintro y (rfl | ⟨hy,_⟩)
    · exact min_le_right _ _
    exact (min_le_left _ _).trans hy.1.le
  rw [firstZero,csInf_lt_iff hb ⟨_,Or.inl rfl⟩]
  simp only [Mesh.roots,lt_iSup_iff]
  constructor
  · rintro ⟨y,(rfl | ⟨hy,he⟩),hu⟩
    · exact Or.inl hu
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hy.1
    obtain ⟨b,hb',hb⟩ := exists_rat_btwn (lt_min hy.2 hu)
    exact Or.inr ⟨a,b,ha,hb,{y},by simp [ha',hb',he],by simp⟩
  rintro (hu | ⟨a,b,ha,hb,A,hA,hc⟩)
  · exact ⟨_,Or.inl rfl,hu⟩
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < A.card by exact_mod_cast hc)
  obtain ⟨⟨hl,hr⟩,he⟩ := hA y hy
  have h := lt_min_iff.mp (hr.trans hb)
  exact ⟨y,Or.inr ⟨⟨ha.trans hl,h.1⟩,he⟩,h.2⟩

theorem firstZero_joint {l r : Ω → ℝ} {g : Ω → C(ℝ,ℝ)}
    (hl : Measurable l) (hr : Measurable r) (hg : Measurable g) :
    Measurable fun ω => firstZero (l ω) (r ω) (g ω) := by
  apply measurable_of_Iio
  intro u
  simp only [preimage,mem_Iio,firstZero_lt,setOf_or,setOf_exists]
  refine MeasurableSet.union (measurableSet_lt hr measurable_const)
    (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_)
  simp only [setOf_and]
  exact (measurableSet_lt hl measurable_const).inter
    ((measurableSet_lt measurable_const (hr.min measurable_const)).inter
      (measurableSet_lt measurable_const ((Mesh.roots_measurable a b).comp hg)))

assert_kernel_only firstZero_joint
end TetraStereo.Engine.RingSaddle.Vary.Anchor

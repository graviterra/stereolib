import TetraStereo.Engine.RingRotorSplitResponseBundle
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Maps.Proper.Basic

/-! # Borel extraction of ordered level hits on a closed window
The extra location d+1 codes absence. No regularity of the level is required. -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology TopologicalSpace
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Response Classical
variable {b d : ℝ}

def hits (b d : ℝ) (f : ℝ → ℝ) (k : ℕ) : Set ℝ :=
  insert (d+1) {y | ∃ x : Fin (k+1) → Icc b d, StrictMono x ∧
    (∀ i, f (x i) = 1/2) ∧ (x (Fin.last k) : ℝ) = y}

def pick (b d : ℝ) (f : ℝ → ℝ) (k : ℕ) := sInf (hits b d f k)

theorem hit_event (b d : ℝ) (k : ℕ) (z : ℝ) :
    MeasurableSet {g : Height b d | ∃ x : Fin (k+1) → Icc b d,
      StrictMono x ∧ (∀ i, g (x i) = 1/2) ∧ (x (Fin.last k) : ℝ) < z} := by
  let X := Fin (k+1) → Icc b d
  let U := {x : X | StrictMono x ∧ (x (Fin.last k) : ℝ) < z}
  let C := {p : Height b d × X | ∀ i, p.1 (p.2 i) = 1/2}
  have hu : IsOpen U := by
    have h : Continuous (fun x : X => (x (Fin.last k) : ℝ)) := by fun_prop
    refine IsOpen.inter ?_ (isOpen_lt h (continuous_const (y := z)))
    change IsOpen {x : X | ∀ i j, i < j → x i < x j}
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)
  have hc : IsClosed C := by
    simp only [C,setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  obtain ⟨K,hK,_,he,_⟩ := hu.exists_iUnion_isClosed
  convert MeasurableSet.iUnion (fun n =>
    (isClosedMap_fst_of_compactSpace _ (hc.inter ((hK n).preimage continuous_snd))).measurableSet) using 1
  ext g
  simp only [mem_setOf_eq,mem_iUnion,mem_image,Prod.exists,mem_inter_iff,mem_preimage,C]
  constructor
  · rintro ⟨x,hx,hg,hz⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp (he.symm ▸ (show x ∈ U from ⟨hx,hz⟩) : x ∈ ⋃ n, K n)
    exact ⟨n,g,x,⟨hg,hn⟩,rfl⟩
  · rintro ⟨n,_,x,⟨hg,hn⟩,rfl⟩
    have h : x ∈ U := he ▸ (mem_iUnion.mpr ⟨n,hn⟩ : x ∈ ⋃ n, K n)
    exact ⟨x,h.1,hg,h.2⟩

theorem pick_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ → ℝ} (hbd : b ≤ d)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (f ω) (Icc b d))
    (hm : ∀ t ∈ Icc b d, Measurable fun ω => f ω t) (k : ℕ) :
    AEMeasurable (fun ω => pick b d (f ω) k) μ := by
  let F := fun g : Height b d => fun t : ℝ =>
    if h : t ∈ Icc b d then g ⟨t,h⟩ else 0
  have hf (g : Height b d) (x : Icc b d) : F g x = g x := by unfold F; rw [dif_pos x.property]
  have hp : Measurable (fun g => pick b d (F g) k) := by
    refine measurable_of_Iio fun z => ?_
    have he (g : Height b d) : pick b d (F g) k < z ↔
        d+1 < z ∨ ∃ x : Fin (k+1) → Icc b d, StrictMono x ∧
          (∀ i, g (x i) = 1/2) ∧ (x (Fin.last k) : ℝ) < z := by
      have hb : BddBelow (hits b d (F g) k) := by
        refine ⟨b,?_⟩
        rintro y (rfl | ⟨x,_,_,rfl⟩)
        · linarith
        exact (x _).property.1
      rw [pick,csInf_lt_iff hb ⟨_,Or.inl rfl⟩]
      simp [hits,hf,and_assoc]
    simp only [preimage,mem_Iio,he,setOf_or]
    exact (MeasurableSet.const _).union (hit_event b d k z)
  apply (hp.comp_aemeasurable (heightPath_meas hbd hc hm)).congr
  filter_upwards [hc] with ω hw
  change pick b d (F (heightPath b d (f ω))) k = _
  simp only [pick,hits,hf,heightPath_eq hw]

assert_kernel_only pick_meas
end TetraStereo.Engine.RingSaddle.Profile.Block

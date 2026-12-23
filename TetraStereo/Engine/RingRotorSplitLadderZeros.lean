import TetraStereo.Engine.RingRotorSplitLadderPaths
import TetraStereo.Engine.RingRotorSplitAngularMean

/-! # Borel counting of distinct interior zeros on continuous paths -/
set_option autoImplicit false
noncomputable section
open Filter Set Real MeasureTheory Topology
open scoped ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.Mesh
local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

private def witnesses (b d : ℝ) (n : ℕ) :=
  {g : C(ℝ,ℝ) | ∃ x : Fin n → Icc b d, StrictMono x ∧
    (∀ i, (x i : ℝ) ∈ Ioo b d) ∧ ∀ i, g (x i) = 0}

private theorem witness_event (b d : ℝ) (n : ℕ) :
    MeasurableSet (witnesses b d n) := by
  let X := Fin n → Icc b d
  let U := {x : X | StrictMono x ∧ ∀ i, (x i : ℝ) ∈ Ioo b d}
  let C := {p : C(ℝ,ℝ) × X | ∀ i, p.1 (p.2 i) = 0}
  have hu : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · change IsOpen {x : X | ∀ i j, i < j → x i < x j}
      simp only [setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)
    · change IsOpen {x : X | ∀ i, (x i : ℝ) ∈ Ioo b d}
      simp only [setOf_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_Ioo.preimage (show Continuous (fun x : X => (x i : ℝ)) by fun_prop)
  have hc : IsClosed C := by
    simp only [C,setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  obtain ⟨K,hK,_,he,_⟩ := hu.exists_iUnion_isClosed
  convert MeasurableSet.iUnion (fun k =>
    (isClosedMap_fst_of_compactSpace _ (hc.inter ((hK k).preimage continuous_snd))).measurableSet) using 1
  ext g
  simp only [witnesses,mem_setOf_eq,mem_iUnion,mem_image,Prod.exists,mem_inter_iff,mem_preimage,C]
  constructor
  · rintro ⟨x,hx,hz,hg⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp (he.symm ▸ (show x ∈ U from ⟨hx,hz⟩) : x ∈ ⋃ k, K k)
    exact ⟨k,g,x,⟨hg,hk⟩,rfl⟩
  · rintro ⟨k,_,x,⟨hg,hk⟩,rfl⟩
    have h : x ∈ U := he ▸ (mem_iUnion.mpr ⟨k,hk⟩ : x ∈ ⋃ k, K k)
    exact ⟨x,h.1,h.2,hg⟩

theorem roots_measurable (b d : ℝ) : Measurable (fun g : C(ℝ,ℝ) => roots g b d) := by
  classical
  refine measurable_of_Ioi fun r => ?_
  convert MeasurableSet.iUnion (fun n : ℕ => MeasurableSet.iUnion
    (fun _ : r < (n : ℝ≥0∞) => witness_event b d n)) using 1
  ext g
  simp only [mem_preimage,mem_Ioi,roots,lt_iSup_iff,mem_iUnion]
  constructor
  · rintro ⟨A,hA,hr⟩
    let e := A.orderIsoOfFin rfl
    let x : Fin A.card → Icc b d := fun i => ⟨e i,Ioo_subset_Icc_self (hA _ (e i).2).1⟩
    exact ⟨A.card,hr,x,fun _ _ h => e.strictMono h,fun i => (hA _ (e i).2).1,
      fun i => (hA _ (e i).2).2⟩
  · rintro ⟨n,hr,x,hx,hy,hg⟩
    let f := fun i => (x i : ℝ)
    have hi : Function.Injective f := Subtype.val_injective.comp hx.injective
    refine ⟨Finset.univ.image f,?_,?_⟩
    · intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨hy i,hg i⟩
    simpa [Finset.card_image_of_injective _ hi] using hr

assert_kernel_only roots_measurable
end TetraStereo.Engine.RingSaddle.Spectral.Mesh

import TetraStereo.Engine.RingRotorSplitCaptureNumbered
import TetraStereo.Engine.RingRotorSplitMatrixCurveLaw

/-! # A Borel test for the complete set of occupied cells without ties -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

local instance assignedMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance assignedBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem Partition.test (H : Partition f b d a) {x : ℝ} (hx : 0 < x)
    (z : ℝ → ℝ) (A : Finset (Fin k)) :
    realizes z b d a x A ↔
      Mesh.roots z (b*x) (d*x) ≤ A.card ∧
        ∀ i ∈ A, ∃ y ∈ Ioo (leftProbes a x i) (rightProbes a x i), z y = 0 := by
  classical
  have hp := H.probes hx
  constructor
  · rintro ⟨p,hs,_,he⟩
    refine ⟨iSup_le fun B => iSup_le fun hB => ?_,fun i hi => ⟨p i,hs i hi⟩⟩
    have h : B ⊆ A.image p := fun y hy =>
      Finset.mem_image.mpr (he y (hB y hy).1 (hB y hy).2)
    exact_mod_cast (Finset.card_le_card h).trans Finset.card_image_le
  · rintro ⟨hm,he⟩
    choose! p hp' hz using he
    have hi : InjOn p A := by
      intro i hi j hj hij
      by_contra hn
      exact Set.disjoint_left.mp (hp.apart hn) (hp' i hi) (hij.symm ▸ hp' j hj)
    refine ⟨p,fun i h => ⟨hp' i h,hz i h⟩,hi,?_⟩
    intro y hy hy'
    apply Finset.mem_image.mp
    by_contra hf
    have hh : ∀ t ∈ insert y (A.image p), t ∈ Ioo (b*x) (d*x) ∧ z t = 0 := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact ⟨hy,hy'⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨hp.inside i (hp' i hi),hz _ hi⟩
    apply not_lt.mpr hm
    refine lt_of_lt_of_le ?_ (le_iSup_of_le (insert y (A.image p)) (le_iSup_of_le hh le_rfl))
    rw [Finset.card_insert_of_notMem hf,Finset.card_image_of_injOn hi]
    exact_mod_cast Nat.lt_succ_self _

theorem Partition.borel (H : Partition f b d a) {x : ℝ} (hx : 0 < x) (A : Finset (Fin k)) :
    MeasurableSet {g : C(ℝ,ℝ) | realizes g b d a x A} := by
  simp_rw [H.test hx]
  rw [setOf_and]
  apply MeasurableSet.inter (measurableSet_le (Mesh.roots_measurable _ _) measurable_const)
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  let l := leftProbes a x i
  let r := rightProbes a x i
  have he : {g : C(ℝ,ℝ) | ∃ y ∈ Ioo l r, g y = 0} = {g : C(ℝ,ℝ) | 0 < Mesh.roots g l r} := by
    ext g
    simp only [mem_setOf_eq,Mesh.roots,lt_iSup_iff]
    constructor
    · rintro ⟨y,hy,hz⟩
      exact ⟨{y},by simpa using And.intro hy hz,by simp⟩
    · rintro ⟨B,hB,hc⟩
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < B.card by exact_mod_cast hc)
      exact ⟨y,hB y hy⟩
  rw [he]
  exact measurableSet_lt measurable_const (Mesh.roots_measurable l r)

assert_kernel_only Partition.borel
end TetraStereo.Engine.RingSaddle.Vary.Anchor

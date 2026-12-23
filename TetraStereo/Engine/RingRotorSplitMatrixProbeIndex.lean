import TetraStereo.Engine.RingRotorSplitMarkedMeas
import TetraStereo.Engine.RingRotorSplitMatrixAnchorPanel

/-! # Probe labels from the turns strictly preceding each scale -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor


def probeIndex (A : Finset ℝ) (x : ℝ) : Fin (A.card+1) :=
  ⟨(A.filter (· < x)).card,Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

theorem probe_eq {A : Finset ℝ} {x y : ℝ} (hx : x ∉ A) (h : x ≤ y) :
    probeIndex A x = probeIndex A y ↔ ∀ z ∈ A, z ∉ Ioo x y := by
  have hs : A.filter (· < x) ⊆ A.filter (· < y) :=
    fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
      (Finset.mem_filter.mp hz).2.trans_le h⟩
  constructor
  · intro he z hz hxy
    have hh : A.filter (· < x) = A.filter (· < y) :=
      Finset.eq_of_subset_of_card_le hs (congrArg Fin.val he).symm.le
    have hu : z ∈ A.filter (· < x) := hh.symm ▸ Finset.mem_filter.mpr ⟨hz,hxy.2⟩
    exact hxy.1.not_gt (Finset.mem_filter.mp hu).2
  · intro he
    have hh : A.filter (· < x) = A.filter (· < y) := by
      refine Finset.Subset.antisymm hs fun z hz => ?_
      obtain ⟨hz,hy⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hz,?_⟩
      exact lt_of_le_of_ne (le_of_not_gt (fun ht => he z hz ⟨ht,hy⟩))
        (fun hzx => hx (hzx ▸ hz))
    exact Fin.ext (congrArg Finset.card hh)

assert_kernel_only probe_eq
end TetraStereo.Engine.RingSaddle.Vary.Anchor

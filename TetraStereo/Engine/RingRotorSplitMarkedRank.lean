import TetraStereo.Engine.RingRotorSplitMarkedPick
import TetraStereo.Engine.RingRotorSplitGapsOrdered
import Mathlib.Data.Finset.Sort

/-! # Exact ranks of half-response roots and the missing-rank sentinel -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology TopologicalSpace
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Response Classical
variable {b d : ℝ}

open Inverse

private theorem rank_le {k m : ℕ} {j : Fin (k+1) → Fin m} (hj : StrictMono j)
    (i : Fin (k+1)) : i.val ≤ (j i).val := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have ht : (j ⟨i,by omega⟩).val < (j ⟨i+1,hi⟩).val := hj (by simp)
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt ht)

theorem pick_exact {m : ℕ} {y : Fin m → ℝ} {K : Curve} (hy : StrictMono y)
    (he : roots K b d = Set.range y) (k : ℕ) :
    pick b d (slope K) k = if h : k < m then y ⟨k,h⟩ else d+1 := by
  have hmem (i : Fin m) : y i ∈ Icc b d ∧ slope K (y i) = 1/2 := by
    change y i ∈ roots K b d
    rw [he]
    exact mem_range_self _
  have hmin (x : Fin (k+1) → Icc b d) (hx : StrictMono x)
      (hf : ∀ i, slope K (x i) = 1/2) :
      ∃ h : k < m, y ⟨k,h⟩ ≤ (x (Fin.last k) : ℝ) := by
    have hm (i) : (x i : ℝ) ∈ Set.range y := he ▸
      (show (x i : ℝ) ∈ roots K b d from ⟨(x i).property,hf i⟩)
    choose j hj using hm
    have hs : StrictMono j := by
      intro i r hir
      apply hy.lt_iff_lt.mp
      rw [hj,hj]
      exact hx hir
    have hn : k ≤ (j (Fin.last k)).val := rank_le hs (Fin.last k)
    exact ⟨hn.trans_lt (j (Fin.last k)).isLt,(hy.monotone (show (⟨k,_⟩ : Fin m) ≤ j (Fin.last k) from hn)).trans_eq (hj _)⟩
  apply IsLeast.csInf_eq
  constructor
  · split
    next h =>
      let x : Fin (k+1) → Icc b d :=
        fun i => ⟨y (Fin.castLE h i),(hmem _).1⟩
      exact Or.inr ⟨x,fun _ _ hij => hy (show Fin.castLE h _ < Fin.castLE h _ from hij),
        fun _ => (hmem _).2,rfl⟩
    next => exact Or.inl rfl
  · rintro r (rfl | ⟨x,hx,hf,rfl⟩)
    · split
      · exact (hmem _).1.2.trans (by linarith)
      · exact le_rfl
    obtain ⟨h,he'⟩ := hmin x hx hf
    rwa [dif_pos h]

assert_kernel_only pick_exact
end TetraStereo.Engine.RingSaddle.Profile.Block

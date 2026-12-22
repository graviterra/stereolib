import TetraStereo.Engine.RingRotorSplitMatrixActual
import Mathlib.Data.Nat.Nth

/-! # Divergent weights on nested constraints admit a divergent diagonal subsequence -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust


open Finset

theorem blocks {w : ℕ → ℝ} (hp : ∀ i, 0 ≤ w i) (p : ℕ → Set ℕ) (ha : Antitone p)
    (hw : ∀ m, ¬ Summable ((p m).indicator w)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ¬ Summable (w ∘ i) ∧
      (∀ n, i n ∈ p 0) ∧ ∀ m, ∀ᶠ n in atTop, i n ∈ p m := by
  classical
  have hb (m : ℕ) : ∃ N, (m : ℝ) < ∑ j ∈ range N, (p m).indicator w j := by
    have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun j => indicator_nonneg (fun _ _ => hp _) j)).mp (hw m)
    exact (h.eventually (eventually_gt_atTop (m:ℝ))).exists
  choose N hN using hb
  let s : Set ℕ := {j | ∃ m, j < N m ∧ j ∈ p m}
  have hs : ¬ Summable (s.indicator w) := by
    intro h
    obtain ⟨m,hm⟩ := exists_nat_gt (∑' j, s.indicator w j)
    refine not_lt_of_ge ((?_: (m:ℝ) ≤ ∑ j ∈ range (N m), s.indicator w j).trans
      (h.sum_le_tsum _ fun j _ => indicator_nonneg (fun i _ => hp i) j)) hm
    refine (hN m).le.trans (sum_le_sum ?_)
    intro j hj
    by_cases he : j ∈ p m
    · have hsj : j ∈ s := ⟨m,mem_range.mp hj,he⟩
      rw [indicator_of_mem hsj,indicator_of_mem he]
    rw [indicator_of_notMem he]
    exact indicator_nonneg (fun i _ => hp i) j
  have hi : s.Infinite := by
    intro hf
    exact hs (summable_of_finite_support (hf.subset support_indicator_subset))
  let e := @Nat.Subtype.orderIsoOfNat s hi.to_subtype
  let i := fun n => (e n).val
  have hm : StrictMono i := (Subtype.strictMono_coe _).comp e.strictMono
  refine ⟨i,hm,?_,?_,?_⟩
  · intro h
    exact hs (summable_subtype_iff_indicator.mp
      ((e.toEquiv.summable_iff (f := fun j : s => w j)).mp h))
  · intro n
    obtain ⟨k,_,hh⟩ := (e n).property
    exact ha (Nat.zero_le k) hh
  intro m
  filter_upwards [hm.tendsto_atTop.eventually (eventually_ge_atTop (∑ j ∈ range m, N j))]
    with n hn
  obtain ⟨k,hk,hh⟩ := (e n).property
  refine ha (show m ≤ k from ?_) hh
  by_contra! h
  exact not_lt_of_ge ((single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)).trans hn) hk

theorem subsequence {w : ℕ → ℝ} (hp : ∀ i, 0 ≤ w i) (p : ℕ → Set ℕ) (ha : Antitone p)
    (hw : ∀ m, ¬ Summable ((p m).indicator w)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ¬ Summable (w ∘ i) ∧ ∀ m, ∀ᶠ n in atTop, i n ∈ p m := by
  obtain ⟨i,hi,h,_,he⟩ := blocks hp p ha hw
  exact ⟨i,hi,h,he⟩

assert_kernel_only blocks
assert_kernel_only subsequence
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graviterra — a finite rank curve recovers its diagonal values

For a list of values in the unit interval, integrate the number of values
above a threshold by summing their truncations there. A symmetric second
difference with any sufficiently small positive step is exactly that step
times the multiplicity of a given diagonal value, including either endpoint.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Profile

open Finset

variable {I : Type} [Fintype I]

def curve (r : I → ℝ) (t : ℝ) := ∑ i, min t (r i)

lemma extend {r s : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (h : ∀ t, 0 ≤ t → t ≤ 1 → curve r t = curve s t) : curve r = curve s := by
  funext t
  by_cases hl : 0 ≤ t
  · by_cases hu : t ≤ 1
    · exact h t hl hu
    have h' (a : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) : curve a t = curve a 1 := by
      apply sum_congr rfl
      intro i _
      rw [min_eq_right ((ha i).2.trans (le_of_not_ge hu)),min_eq_right (ha i).2]
    rw [h' r hr,h' s hs,h 1 zero_le_one le_rfl]
  apply sum_congr rfl
  intro i _
  rw [min_eq_left ((le_of_not_ge hl).trans (hr i).1),
    min_eq_left ((le_of_not_ge hl).trans (hs i).1)]

def Away (t h x : ℝ) := x = t ∨ x ≤ t-h ∨ t+h ≤ x

lemma step (t : ℝ) (s : Finset ℝ) : ∃ h, 0 < h ∧ ∀ x ∈ s, Away t h x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨h,hp,ha⟩ := ih
    have small : ∃ k, 0 < k ∧ k ≤ h ∧ Away t k x := by
      rcases lt_trichotomy x t with e|e|e
      · exact ⟨min h (t-x),lt_min hp (sub_pos.mpr e),min_le_left _ _,
          .inr (.inl (le_sub_comm.mpr (min_le_right _ _)))⟩
      · exact ⟨h,hp,le_rfl,.inl e⟩
      exact ⟨min h (x-t),lt_min hp (sub_pos.mpr e),min_le_left _ _,
        .inr (.inr (by linarith only [min_le_right h (x-t)]))⟩
    obtain ⟨k,hk,hle,he⟩ := small
    refine ⟨k,hk,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact he
    rcases ha y hy with h'|h'|h'
    · exact .inl h'
    · exact .inr (.inl (h'.trans (sub_le_sub_left hle _)))
    exact .inr (.inr (by linarith only [hle,h']))

lemma term {x t h : ℝ} (hp : 0 < h) (he : Away t h x) :
    min t x + min t x - min (t-h) x - min (t+h) x = if x=t then h else 0 := by
  rcases he with rfl|hl|hr
  · rw [min_self,min_eq_left (sub_le_self _ hp.le),min_eq_right (le_add_of_nonneg_right hp.le),
      if_pos rfl]
    ring
  · have hx := hl.trans_lt (sub_lt_self _ hp)
    rw [if_neg hx.ne,min_eq_right hx.le,min_eq_right hl,
      min_eq_right (hx.le.trans (le_add_of_nonneg_right hp.le))]
    ring
  have hx := (lt_add_of_pos_right t hp).trans_le hr
  rw [if_neg hx.ne',min_eq_left hx.le,min_eq_left ((sub_le_self t hp.le).trans hx.le),
    min_eq_left hr]
  ring

theorem second_difference (r : I → ℝ) {t h : ℝ} (hp : 0 < h)
    (he : ∀ i, Away t h (r i)) :
    curve r t + curve r t - curve r (t-h) - curve r (t+h) =
      (Fintype.card {i // r i = t} : ℝ) * h := by
  unfold curve
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    Fintype.card_subtype,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => term hp (he i)

theorem recover {r s : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (h : ∀ t, 0 ≤ t → t ≤ 1 → curve r t = curve s t) :
    ∃ e : I ≃ I, ∀ i, s (e i) = r i := by
  classical
  have same := extend hr hs h
  have hcard (t : ℝ) : Fintype.card {i // r i = t} = Fintype.card {i // s i = t} := by
    obtain ⟨k,hk,he⟩ := step t (univ.image r ∪ univ.image s)
    have h₁ := second_difference r hk (fun i => he _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
    have h₂ := second_difference s hk (fun i => he _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
    rw [same] at h₁
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hk.ne' (h₁.symm.trans h₂))
  let e (t : ℝ) := Fintype.equivOfCardEq (hcard t)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

#print axioms step
#print axioms second_difference
#print axioms recover

end Graviterra.Hat.Arithmetic.Profile

import TetraStereo.Replication.DelayTriangleCount
import TetraStereo.Replication.DelayPositions
import TetraStereo.Replication.GraphOptimum
import Mathlib.Data.Fin.VecNotation

/-!
# Exact unrestricted integer delay on three rivals

The sharp cost is three singleton paths, each of the three edge weights
once, and the product of the two smallest weights. Zero weights are allowed.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
universe v

theorem delay_triangle_bound {J : Type*} [Fintype J] (G : Graph (Fin 3))
    (g : Fin 3 → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j:ℝ)) :
    triangleCost (G.q 0 1) (G.q 1 2) (G.q 2 0) ≤ ∑ j, w j := by
  obtain ⟨leg,win,card⟩ := positions G g hg w hw
  rw [← card]
  refine triangle_slots G.q G.diag G.symm _ leg.single win ?_
  intro i k e S hs
  classical
  let v := fun a => if a ∈ S then 1 else (0:ℕ)
  have vs : (∑ a, v a) = S.card := by
    rw [show v = fun a => if a ∈ S then 1 else (0:ℕ) from rfl, ← sum_filter,
      show univ.filter (fun a => a ∈ S) = S by ext; simp]
    simp
  have eq (r) : ∑ a, g r a.1 * (v a:ℝ) = ∑ a ∈ S, g r a.1 := by
    simp only [v,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,show univ.filter (fun a => a ∈ S) = S by ext; simp]
  simpa only [eq] using leg.block i k e v (vs.trans_le hs)

private theorem path_value (G : Graph (Fin 3)) (f : Fin 3 → ℕ) (a b c : Fin 3)
    (ord : f a < f b) (ord' : f b < f c) (hs : ∀ x : Fin 3 → ℕ, ∑ i, x i = x a+x b+x c) :
    ∑ i, paths G f i = 3+G.q a b+G.q b c+G.q c a+G.q a b*G.q b c := by
  have h := ord.trans ord'
  have s : paths G f a = 1 := by
    rw [paths,hs]
    simp [not_lt.mpr ord.le,not_lt.mpr h.le]
  have t : paths G f b = 1+G.q a b := by
    rw [paths,hs]
    simp [ord,not_lt.mpr ord'.le,s,G.symm b a]
  have u : paths G f c = 1+G.q c a+G.q b c*(1+G.q a b) := by
    rw [paths,hs]
    simp [h,ord',s,t,G.symm c b,add_assoc]
  rw [hs,s,t,u]
  ring

theorem triangle_paths (G : Graph (Fin 3)) :
    ∃ f : Fin 3 → ℕ, Function.Injective f ∧
      ∑ i, paths G f i = triangleCost (G.q 0 1) (G.q 1 2) (G.q 2 0) := by
  unfold triangleCost
  rcases le_total (G.q 0 1 * G.q 1 2) (min (G.q 1 2 * G.q 2 0) (G.q 2 0 * G.q 0 1)) with h|h
  · let f : Fin 3 → ℕ := ![0,1,2]
    have hI : ∀ i j, f i = f j → i = j := by unfold f; decide +kernel
    refine ⟨f,fun {i j} => hI i j,?_⟩
    rw [min_eq_left h]
    exact path_value G f 0 1 2 (by unfold f; decide) (by unfold f; decide) (fun x => by rw [Fin.sum_univ_three])
  rw [min_eq_right h]
  rcases le_total (G.q 1 2 * G.q 2 0) (G.q 2 0 * G.q 0 1) with k|k
  · let f : Fin 3 → ℕ := ![2,0,1]
    have hI : ∀ i j, f i = f j → i = j := by unfold f; decide +kernel
    refine ⟨f,fun {i j} => hI i j,?_⟩
    rw [min_eq_left k,path_value G f 1 2 0 (by unfold f; decide) (by unfold f; decide)
      (fun x => by rw [Fin.sum_univ_three]; omega)]
    ring
  · let f : Fin 3 → ℕ := ![1,2,0]
    have hI : ∀ i j, f i = f j → i = j := by unfold f; decide +kernel
    refine ⟨f,fun {i j} => hI i j,?_⟩
    rw [min_eq_right k,path_value G f 2 0 1 (by unfold f; decide) (by unfold f; decide)
      (fun x => by rw [Fin.sum_univ_three]; omega)]
    ring

private theorem totals (G : Graph (Fin 3)) (f : Fin 3 → ℕ) (i : Fin 3) :
    ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1 := by
  rw [gains_sum (ordered G f) (fun j => (paths G f j : ℝ))]
  have he := congrFun (paths_fixed G f) i
  unfold step at he
  linarith

/-- A cheapest order attains the unrestricted integer optimum for every
assignment of three pair budgets, including missing edges. -/
theorem triangle_delay (G : Graph (Fin 3)) :
    ∃ f : Fin 3 → ℕ, Cheapest G f ∧
      (∑ i, paths G f i) = triangleCost (G.q 0 1) (G.q 1 2) (G.q 2 0) ∧
      Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : Fin 3 → J → ℝ), Legal G g →
        ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
          (∑ i, paths G f i) ≤ ∑ j, w j := by
  obtain ⟨f,hf,eq⟩ := triangle_paths G
  refine ⟨f,⟨hf,?_⟩,eq,legal_gains (order_form G f hf),totals G f,?_⟩
  · intro t ht
    rw [eq]
    exact delay_triangle_bound G _ (legal_gains (order_form G t ht)) (paths G t)
      (fun i => (totals G t i).symm ▸ one_pos)
  · intro J _ g hg w hw
    rw [eq]
    exact delay_triangle_bound G g hg w hw

#print axioms delay_triangle_bound
#print axioms triangle_paths
#print axioms triangle_delay
end Replication.GraphMargin

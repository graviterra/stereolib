import TetraStereo.Replication.DelayPrefix
import TetraStereo.Replication.DelayPositions
import TetraStereo.Replication.DelayTriangleActive

/-!
# A simultaneous necessary condition on every integer win

The two families of witnesses must fit in the same per-row counts.
This couples the activation and prefix inequalities without assuming
the positive gains within one row are equal.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

structure FitsDelay (G : Graph I) (N : I → ℕ) (d : I → I → ℕ)
    (F : I → Finset I → ℕ) : Prop where
  room : ∀ i, 1 + (∑ j, d i j) ≤ N i
  edge : ∀ i j, 0 < G.q i j →
    (1 + (∑ k, d i k) ≤ d i j + d j i ∧
      G.q i j * (1 + ∑ k, d i k) ≤ (G.q i j + 1) * d i j + d j i) ∨
    (1 + (∑ k, d j k) ≤ d j i + d i j ∧
      G.q i j * (1 + ∑ k, d j k) ≤ (G.q i j + 1) * d j i + d i j)
  pos : ∀ i S, 0 < F i S
  start : ∀ i, F i ∅ = 1
  mono : ∀ i, Monotone (F i)
  bound : ∀ i, F i univ ≤ N i
  law : ∀ i j, i ≠ j → ∀ S T : Finset I, j ∉ S → i ∉ T →
    G.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S

theorem fits_delay {J : Type*} [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ N d F, FitsDelay G N d F ∧ (∑ i, N i) ≤ ∑ j, w j := by
  classical
  obtain ⟨legal,win,card⟩ := positions G g hg w hw
  obtain ⟨F,p,s,m,_,budget,b,l⟩ := prefix_rows G _ legal win
  obtain ⟨d,_,r,e⟩ := activation_rows G.q G.diag G.symm _ legal.single win
    (prefix_block G _ legal)
  exact ⟨_,d,F,⟨r,e,p,s,m,b,l⟩,budget.trans_eq card⟩

#print axioms fits_delay
end Replication.GraphMargin

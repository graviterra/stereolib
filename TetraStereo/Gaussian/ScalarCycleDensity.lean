import TetraStereo.Gaussian.ScalarCycleRank
import TetraStereo.Gaussian.ScalarIteration
import TetraStereo.Gaussian.ShearRelabel
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Graviterra — a finite cyclic permutation passes the full length-m test

Read only coordinate zero of each entry of a list following the
rotation. The m reads recover all m components of its first entry.
The diagonal rank lemma then proves the column inequality.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarIteration
variable {n : ℕ} (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

abbrev Copies (n : ℕ) := Fin (n+1)
def shift (n : ℕ) := relabel u hu (finRotate (n+1))

theorem graph (n : ℕ) : (ambient (model (Copies n) u hu)).alg.has
    (ScalarTerms.graph (shift u hu n)) := has_graph _ (relabelOp _ _ _)

theorem bijective (n : ℕ) : Bijective (shift u hu n) :=
  relabel_bijective u hu (finRotate (n+1))

theorem shift_broadcast (i : Copies n) (x : V (Copies n) u hu) :
    shift u hu n (broadcast u hu i x) = broadcast u hu i x := by
  obtain ⟨f,rfl⟩ := onto _ x
  rfl

theorem broadcast_step (i : Fin n) (x : V (Copies n) u hu) :
    broadcast u hu i.castSucc (shift u hu n x) = broadcast u hu i.succ x := by
  obtain ⟨f,rfl⟩ := onto _ x
  change broadcast u hu (finRotate _ i.castSucc) (realize (model (Copies n) u hu) f) = _
  rw [show finRotate _ i.castSucc = i.succ from finRotate_of_lt i.isLt]

theorem travel (i : Copies n) (x : V (Copies n) u hu) :
    broadcast u hu 0 ((shift u hu n)^[i.val] x) = broadcast u hu i x := by
  induction i using Fin.induction generalizing x with
  | zero => rfl
  | succ i ih =>
    exact (ih (shift u hu n x)).trans (broadcast_step u hu i x)

variable {u hu} {J : Type} [Fintype J] {D : Old (V (Copies n) u hu)}
  {P : Set (Index n J → V (Copies n) u hu)}

omit [Fintype J] in
theorem decode (v : Index n J → V (Copies n) u hu)
    (hv : v ∈ list (shift u hu n) P) (f : broadcast u hu (0 : Copies n) ∘ v = 0) : v = 0 := by
  have e (j : J) (i : Copies n) : v (i,j) = (shift u hu n)^[i.val] (v (0,j)) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact ((res_zero _ _ _ _).mp hv.2 (i,j)).trans
        ((congrArg (shift u hu n) ih).trans (iterate_succ_apply' _ _ _).symm)
  have z (j : J) : v (0,j) = 0 := by
    apply separate u hu
    intro i
    rw [← travel,← e]
    exact congrFun f (i,j)
  funext ⟨i,j⟩
  induction i using Fin.induction with
  | zero => exact z j
  | succ i ih =>
    exact ((res_zero _ _ _ _).mp hv.2 (i,j)).trans
      ((congrArg (shift u hu n) ih).trans (shift u hu n).map_zero)

theorem density (hd : InAmbient (ambient (model (Copies n) u hu)) D)
    (h : ∀ e : Selector (Copies n), Preserves D (frame u hu e)) :
    Density D (shift u hu n) n := by
  intro A _ Q hq
  let a := list (shift u hu n) Q
  have c := broadcast_graph u hu (0 : Copies n)
  have la := labeled (graph u hu n) (hd hq)
  have eq : rank a = rank (diagonal a 0) := injection c la decode
  have le : rank (diagonal a (0 : Copies n)) ≤ rank (diagonal Q 0) :=
    mono (ranks _) (image_has (act_has c) la) (image_has (act_has c) (hd hq))
      (image_mono (fun _ h => h.1))
  have r := diagonal_rank (hd hq) (fun e => h e hq) 0
  simp only [Copies,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at r
  exact (mul_le_mul_of_nonneg_left (eq.trans_le le) (show 0 ≤ (n : ℝ)+1 by positivity)).trans_eq r

#print axioms graph
#print axioms bijective
#print axioms travel
#print axioms decode
#print axioms density

end Graviterra.Gaussian.Cycle
end

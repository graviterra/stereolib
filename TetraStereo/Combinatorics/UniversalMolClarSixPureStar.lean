import TetraStereo.Combinatorics.UniversalMolClarSixPureRoutes
import TetraStereo.Combinatorics.UniversalMolClarLoopStarPatch

/-! # The exceptional trade is exactly the linked three-drawing star

Both doubled drawings are spanning cycles. Their orientations
are unique up to reversing the two rows.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Six Six.Pure Matching
open scoped Classical
noncomputable section

def P : Drawing50 := ⟨Circle.pStar,Circle.valid.1.2⟩
def Q : Drawing50 := ⟨Circle.qStar,Circle.valid.2.1.2⟩
def R : Drawing50 := ⟨Circle.rStar,Circle.valid.2.2.2⟩

theorem pq : P ≠ Q := fun e => Circle.star_site.left (congrArg (fun p : Drawing50 => p.val 8) e)
theorem pr : P ≠ R := fun e => Circle.star_site.right (congrArg (fun p : Drawing50 => p.val 8) e)
theorem qr : Q ≠ R := by
  intro e
  have t := congrArg (fun p : Drawing50 => p.val 8) e
  exact (by decide +kernel : Q.val 8 ≠ R.val 8) t

theorem cluster_left : graph 5 false = duo P R := by
  symm
  rw [represents]
  unfold SamePair
  decide +kernel

theorem cluster_right : graph 5 true = duo P Q := by
  symm
  rw [represents]
  unfold SamePair
  decide +kernel

theorem full (b : Bool) :
    distance P (if b then Q else R) = Fintype.card Idx := by
  have ne : ∀ (v : Bool) (i : Idx), P.val i ≠ (if v then Q else R).val i := by decide +kernel
  have e : active P.val (if b then Q else R).val = univ := by
    ext i
    simp [active,ne b i]
  rw [distance,e,card_univ]

variable {x y z : Drawing50}

theorem oriented (w f : Idx → Idx) (c : (∀ i, w (f i) = i) ∧
    ∀ i : Fin 24, z.val (w i.castSucc) = P.val (w i.succ))
    (s : SamePair x.val y.val z.val P.val) (start : x.val (w 0) = z.val (w 0)) :
    x = z := by
  have step (i : Idx) : x.val (w i) = z.val (w i) := by
    induction i using Fin.induction with
    | zero => exact start
    | succ i ih =>
      exact forced (l := []) s (beq_iff_eq.mpr (c.2 i)) ih
  exact Subtype.ext (Equiv.ext fun i => by simpa only [c.1 i] using step (f i))

theorem ordered (w f : Idx → Idx) (c : (∀ i, w (f i) = i) ∧
    ∀ i : Fin 24, z.val (w i.castSucc) = P.val (w i.succ))
    (e : duo x y = duo P z) : (x = P ∧ y = z) ∨ (x = z ∧ y = P) := by
  have s := (same_iff.mp e).flip
  rcases s (w 0) with t|t
  · have l := oriented w f c s t.1
    refine .inr ⟨l,duo_cancel (P := z) ?_⟩
    rw [←l,e,duo_comm P,l]
  have l := oriented w f c s.reverse t.2
  refine .inl ⟨duo_cancel (P := z) ?_,l⟩
  rw [←l,duo_comm y,e,duo_comm P,l]

theorem exceptional {v : Bool} (e : duo x y = graph 5 v) :
    (x = P ∧ (y = Q ∨ y = R)) ∨ ((x = Q ∨ x = R) ∧ y = P) := by
  cases v
  · rw [cluster_left] at e
    rcases ordered Circle.walkR Circle.posR (by decide +kernel) e with ⟨x,y⟩|⟨x,y⟩
    · exact .inl ⟨x,.inr y⟩
    exact .inr ⟨.inr x,y⟩
  rw [cluster_right] at e
  rcases ordered Circle.walkQ Circle.posQ (by decide +kernel) e with ⟨x,y⟩|⟨x,y⟩
  · exact .inl ⟨x,.inl y⟩
  exact .inr ⟨.inl x,y⟩

assert_kernel_only exceptional
end
end TetraStereo.Clar.Patch50.Rigidity

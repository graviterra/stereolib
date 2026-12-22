import TetraStereo.Gaussian.ColumnInvariantRank
import TetraStereo.Gaussian.ScalarIteration

/-!
# Graviterra — the power-column estimate for invariant old relations

The two local algebra hypotheses concern only unary labels and total
graphs. They are not asserted for the whole Gaussian diagram. Neither
the metric completion nor the construction of an invariant minimizer is
needed for this step. Only the graph of the single evaluated scalar has
to be arithmetic.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set Hat ScalarTerms ScalarTable ScalarIteration
variable {S : Hat.System} {D : Old (Space S)} {E : Type} [Field E]
  {f : E →+* AddMonoid.End (Space S)} {B : Subfield E} {c : E}
  {J : Type} {n : ℕ} {P : Set (Index n J → Space S)}

theorem list_eq : list (f c) P = contact f (fun i : Fin (n+1) => c ^ i.val) P := by
  ext x
  constructor
  · intro h
    refine ⟨h.1,select first x,?_⟩
    funext ⟨i,j⟩
    change f (c ^ i.val) (x (0,j)) = x (i,j)
    induction i using Fin.induction with
    | zero =>
      rw [Fin.val_zero,pow_zero,map_one]
      rfl
    | succ i ih =>
      rw [Fin.val_succ,pow_succ',map_mul]
      exact (congrArg (f c) ih).trans ((res_zero ..).mp h.2 (i,j)).symm
  rintro ⟨hx,y,rfl⟩
  refine ⟨hx,(res_zero ..).mpr ?_⟩
  intro p
  change f (c ^ (p.1.val+1)) (y p.2) = f c (f (c ^ p.1.val) (y p.2))
  rw [pow_succ',map_mul]
  rfl

variable [Fintype J] (hd : InAmbient (ambient S) D) (hs : Simple D) (cen : Center D f B)
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))

include hd hs cen hc

theorem integral (hp : D.has P) (inv : Invariant D P) :
    (∃ m : ℕ, rank P = (m : ℝ)) ∧ (∃ k : ℕ, rank (list (f c) P) = (k : ℝ)) := by
  obtain ⟨_,fr,rows⟩ := inv.describe hd hs cen hp
  refine ⟨⟨_,fr.rank (ranks S) (hd hp)⟩,?_⟩
  have h := labeled hc (hd hp)
  rw [list_eq] at h ⊢
  obtain ⟨_,free⟩ := (rows.stable.extend_field.contact _).free h
  exact ⟨_,free.rank (ranks S) h⟩

theorem column (hi : LinearIndependent B (fun i : Fin (n+1) => c ^ i.val))
    (hp : D.has P) (inv : Invariant D P) :
    ((n : ℝ)+1) * rank (list (f c) P) ≤ rank P := by
  obtain ⟨_,_,rows⟩ := inv.describe hd hs cen hp
  have h := labeled hc (hd hp)
  rw [list_eq] at h ⊢
  have b := rows.stable.bound (ranks S) (hd hp) hi h
  rw [Fintype.card_fin,Nat.cast_succ] at b
  exact b

#print axioms list_eq
#print axioms integral
#print axioms column

end Graviterra.ColumnInvariant
end

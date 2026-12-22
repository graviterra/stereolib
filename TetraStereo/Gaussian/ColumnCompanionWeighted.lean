import TetraStereo.Gaussian.ColumnCompanionCore
import TetraStereo.Gaussian.ColumnMinimumDiagram

/-!
# Graviterra — the independent-column estimate for every old relation

Choose the greatest minimizer of the rank deficit for a single
arithmetic column. Every old graph map preserves the column and hence
this minimizer. Its coefficient equations then prove the estimate for
the entire old diagram.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function ScalarTerms Hat ColumnInvariant
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {I E : Type} [Fintype I] [Field E] {f : E →+* AddMonoid.End (Space S)}
  {e : I → E} {B : Subfield E}

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ) (hs : Simple D) (cen : Center D f B)
  (hg : ∀ i, (ambient S).alg.has (ScalarTerms.graph (f (e i))))
  (keep : ∀ i, ScalarTable.Preserves D (f (e i))) (hi : LinearIndependent B e)

include hd cl lin hs cen hg keep hi

theorem all_columns : Bound (ranked S) D f e := by
  intro J _ Q hq
  let W : Unit → Set (I × J → Space S) := fun _ => range (col f e)
  let d := (Fintype.card I : ℝ)
  have hw : ∀ j, (ambient S).alg.has (W j) := fun _ => col_range hg
  obtain ⟨P,hp,m,_,k⟩ := ColumnMinimum.weighted hd cl lin 1 (fun _ => d) W
    (fun _ => Nat.cast_nonneg _) hw
  have inv : Invariant D P := by
    intro T ht
    apply k T ht
    rintro _ _ ⟨x,rfl⟩
    exact ⟨T ∘ x,funext fun p => (commutes (keep p.1) ht (x p.2)).symm⟩
  obtain ⟨_,_,rows⟩ := inv.describe hd hs cen hp
  have nonneg : d * rank (contact f e P) ≤ rank P :=
    rows.stable.bound (ranks S) (hd hp) hi ((ambient S).alg.cap (hd hp) (hw ()))
  have le := m Q hq
  simp only [ColumnMinimum.value,Fintype.sum_unique,one_mul] at le
  exact sub_nonneg.mp ((sub_nonneg.mpr nonneg).trans le)

theorem context [Nonempty I] : Context (ambient S) D f e :=
  ⟨ranks S,hd,lin,hg,⟨Classical.arbitrary I,hi.ne_zero _⟩,keep,
    all_columns hd cl lin hs cen hg keep hi⟩

#print axioms all_columns
#print axioms context

end Graviterra.ColumnCompanion
end

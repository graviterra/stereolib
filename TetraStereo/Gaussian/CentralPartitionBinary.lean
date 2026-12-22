import TetraStereo.Gaussian.CentralPartition
import TetraStereo.Gaussian.CentralPartitionSlopes

/-!
# Graviterra — the common coefficient bound from binary relations alone

No unary summands or decomposition are assumed here. The whole scalar
action must preserve old labels. Only the one tested graph must have
an ambient rank.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarIteration ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {E : Type} [Field E]
  {f : E →+* AddMonoid.End (Space S)} {B : Subfield E} {c : E} {n : ℕ}
  (hd : InAmbient (ambient S) D) (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : ∀ e, Preserves D (f e))
include hd hc keep

theorem Directions.single (h : Directions D f B)
    (ind : LinearIndependent B (fun i : Fin (n+1) => c ^ i.val))
    {P : Set (Index n Unit → Space S)} (hp : D.has P) (inv : ColumnInvariant.Invariant D P) :
    ((n : ℝ)+1) * rank (list (f c) P) ≤ rank P := by
  let a := fun i : Index n Unit => c ^ i.1.val
  have independent : LinearIndependent B a :=
    ind.comp Prod.fst (fun _ _ e => Prod.ext e (Subsingleton.elim _ _))
  have l := labeled hc (hd hp)
  have e : rank (list (f c) P) = rank (select first '' list (f c) P) := by
    apply select_rank (ranks S) l
    intro v hv z
    rw [← as_column hv,z]
    funext p
    exact iterate_fixed (f c).map_zero _
  rw [e]
  have b : (Fintype.card (Index n Unit) : ℝ) * rank (select first '' list (f c) P) ≤ rank P := by
    apply axis_rank (ranks S) (image_has (select_has (ambient S).alg first) l) (hd hp)
    rintro i _ ⟨v,hv,rfl⟩
    rw [ColumnInvariant.list_eq] at hv
    obtain ⟨z,y,rfl⟩ := hv
    change ColumnInvariant.axis i (f (c ^ (0 : Fin (n+1)).val) (y ())) ∈ P
    rw [Fin.val_zero,pow_zero,map_one]
    exact h.axes hd (fun e => keep e hp) hp
      (fun e _ t => ColumnMinimum.commute (keep e) t) inv independent (x := y ()) z i
  simpa only [Index,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one,
    Nat.cast_succ] using b

variable [Module ℚ (Space S)] (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ)
include cl lin

theorem Directions.density (h : Directions D f B)
    (ind : LinearIndependent B (fun i : Fin (n+1) => c ^ i.val)) :
    Density D (f c) n := by
  apply (single_test hd hc cl lin).mpr
  intro Q hq
  obtain ⟨P,hp,m,_,k⟩ := ColumnMinimum.worst hd cl lin hc n Unit
  have inv : ColumnInvariant.Invariant D P :=
    fun T ht => k T ht (ColumnMinimum.commute (keep c) ht)
  have best := h.single hd hc keep ind hp inv
  exact sub_nonneg.mp ((sub_nonneg.mpr best).trans (m Q hq))

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Directions.single
#print axioms Graviterra.CentralPartition.Directions.density

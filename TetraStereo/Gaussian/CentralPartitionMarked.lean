import TetraStereo.Gaussian.CentralPartitionCore
import TetraStereo.Gaussian.CentralPartition

/-!
# Graviterra — reducing a failed column of arbitrary length to arities one and two

A failure of any independent power-column bound yields a positive unary
rank defect on an invariant old binary relation. Its witness domain
can be taken in any chosen extension by the marked graph. No closure
or splitting of the extension is required.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarIteration ScalarTable ColumnInvariant
variable {S : Hat.System} {D L : Old (Space S)} {E : Type} [Field E]
  {f : E →+* AddMonoid.End (Space S)} {B : Subfield E} {c : E} {n : ℕ}
  {P : Set (Index n Unit → Space S)}

def powersAt (c : E) (n : ℕ) (i : Index n Unit) := c ^ i.1.val

theorem first_set : select first '' list (f c) P = node (starts f (powersAt c n) P) := by
  have e (y : Unit → Space S) : col f (fun i : Fin (n+1) => c ^ i.val) y =
      (fun i : Index n Unit => f (powersAt c n i) (y ())) := by
    funext ⟨i,⟨⟩⟩
    rfl
  rw [ColumnInvariant.list_eq]
  ext v
  constructor
  · rintro ⟨_,⟨z,y,rfl⟩,rfl⟩
    change (fun i : Index n Unit => f (c ^ i.1.val)
      (f (c ^ (0 : Fin (n+1)).val) (y ()))) ∈ P
    rw [Fin.val_zero,pow_zero,map_one]
    exact (e y) ▸ z
  intro hv
  refine ⟨_,⟨?_,v,rfl⟩,?_⟩
  · rw [e]
    exact hv
  funext j
  change f (c ^ (0 : Fin (n+1)).val) (v j) = v j
  rw [Fin.val_zero,pow_zero,map_one]
  rfl

theorem named_powers (hc : L.has (ScalarTerms.graph (f c))) (m : ℕ) :
    L.has (ScalarTerms.graph (f (c^m))) := by
  induction m with
  | zero =>
    rw [pow_zero,map_one]
    exact L.diag
  | succ m ih =>
    rw [pow_succ',map_mul]
    exact old_comp (T := f c) (U := f (c^m)) hc ih

variable (hd : InAmbient (ambient S) D) (hl : InAmbient (ambient S) L)
  (inc : Extends L D) (named : ∀ b : B, Central D (f b.val))
  (hc : L.has (ScalarTerms.graph (f c))) (keep : ∀ e, Preserves D (f e))
include hd hl inc named hc keep

theorem Covers.single (h : Covers D L f B)
    (ind : LinearIndependent B (fun i : Fin (n+1) => c ^ i.val))
    (hp : D.has P) (inv : Invariant D P) :
    ((n : ℝ)+1) * Hat.rank (list (f c) P) ≤ Hat.rank P := by
  have e : Hat.rank (list (f c) P) = Hat.rank (select first '' list (f c) P) := by
    apply select_rank (ranks S) (labeled (hl hc) (hd hp))
    intro v hv z
    rw [← as_column hv,z]
    funext p
    exact iterate_fixed (f c).map_zero _
  rw [e,first_set]
  have independent : LinearIndependent B (powersAt c n) :=
    ind.comp Prod.fst (fun _ _ e => Prod.ext e (Subsingleton.elim _ _))
  have b := h.rank (a := powersAt c n) hd inc named (fun a => keep a hp) hp
    (fun a _ t => ColumnMinimum.commute (keep a) t) inv
    (fun i => named_powers hc i.1.val) (ranks S) independent
  simpa only [Index,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one,
    Nat.cast_succ] using b

variable [Module ℚ (Space S)] (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ)
include cl lin

theorem marked_obstruction (ind : LinearIndependent B (fun i : Fin (n+1) => c ^ i.val))
    (bad : ¬ Density D (f c) n) : Obstruction (ranked S) D L f B := by
  apply (obstruction_iff (ranks S) hd hl named).mpr
  intro h
  apply bad
  apply (single_test hd (hl hc) cl lin).mpr
  intro Q hq
  obtain ⟨P,hp,m,_,k⟩ := ColumnMinimum.worst hd cl lin (hl hc) n Unit
  have inv : Invariant D P := fun T ht => k T ht (ColumnMinimum.commute (keep c) ht)
  have best := h.single hd hl inc named hc keep ind hp inv
  exact sub_nonneg.mp ((sub_nonneg.mpr best).trans (m Q hq))

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.first_set
#print axioms Graviterra.CentralPartition.Covers.single
#print axioms Graviterra.CentralPartition.marked_obstruction

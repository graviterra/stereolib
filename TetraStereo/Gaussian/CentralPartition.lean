import TetraStereo.Gaussian.CentralPartitionRank
import TetraStereo.Gaussian.ScalarColumnWidth
import TetraStereo.Gaussian.ColumnInvariant

/-!
# Graviterra — global density using the center alone

Invariant unary summands and local scalar agreement for central old maps
replace disintegration, a choice of pointwise models and local simplicity.
The only ambient scalar graph needed here is the operator under test.
The ranked arithmetic lattice supplies literal unary meets, the greatest
minimizer and reduction from all widths to one initial vector.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarIteration ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {E : Type} [Field E]
  {f : E →+* AddMonoid.End (Space S)} {B : Subfield E} {c : E} {n : ℕ}
  {X : AddMonoid.End (Space S)}

def column (X : AddMonoid.End (Space S)) (n : ℕ) (i : Index n Unit) :
    Space S →+ Space S := X^i.1.val

theorem power (keep : Preserves D X) (m : ℕ) :
    Preserves D (X^m : AddMonoid.End (Space S)) := by
  intro I _ P hp v hv
  induction m with
  | zero => rw [pow_zero]; exact hv
  | succ m ih =>
    rw [pow_succ']
    exact keep hp _ ih

theorem powers (keep : Preserves D (f c)) (m : ℕ) : Preserves D (f (c^m)) := by
  rw [map_pow]
  exact power keep _

theorem visible_central (keep : Preserves D (f c)) (named : D.has (ScalarTerms.graph (f c))) :
    Central D (f c) :=
  ⟨named,fun _ hu x => (ColumnMinimum.commute keep hu x).symm⟩

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (lin : WithLinear D ℚ)
include hd cl lin

theorem closed_meets : Meets D := by
  intro J A ha
  exact (ColumnMinimum.arity hd cl lin Unit).all
    (fun j => {v : Unit → Space S | v () ∈ A j}) ha

variable (split : Events D)
include split

omit cl in
theorem Isolated.single (h : Isolated D (column X n))
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
    {P : Set (Index n Unit → Space S)} (hp : D.has P) (inv : ColumnInvariant.Invariant D P) :
    ((n : ℝ)+1) * rank (list X P) ≤ rank P := by
  have maps (i : Index n Unit) : ∀ y ∈ P, column X n i ∘ y ∈ P := power keep _ hp
  have inj : Injective (column X n (0,())) := by
    change Injective ⇑(X^0)
    rw [pow_zero]
    exact fun _ _ k => k
  have e : (Fintype.card (Index n Unit) : ℝ) * rank (list X P) ≤ rank P := by
    apply h.bound (ranks S) lin hd split maps hp inv _ inj
      (labeled hx (hd hp)) (fun _ hv => hv.1)
    intro v hv
    refine ⟨v (0,()),?_⟩
    rintro ⟨i,⟨⟩⟩
    change (X^i.val) (v (0,())) = v (i,())
    induction i using Fin.induction with
    | zero =>
      rw [Fin.val_zero,pow_zero]
      rfl
    | succ i ih =>
      rw [Fin.val_succ,pow_succ']
      exact (congrArg X ih).trans ((res_zero ..).mp hv.2 (i,())).symm
  simpa only [Index,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one,
    Nat.cast_succ] using e

theorem Isolated.density (h : Isolated D (column X n))
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X) :
    Density D X n := by
  apply (single_test hd hx cl lin).mpr
  intro Q hq
  obtain ⟨P,hp,m,_,k⟩ := ColumnMinimum.worst hd cl lin hx n Unit
  have inv : ColumnInvariant.Invariant D P :=
    fun T ht => k T ht (ColumnMinimum.commute keep ht)
  have best := h.single hd lin split hx keep hp inv
  exact sub_nonneg.mp ((sub_nonneg.mpr best).trans (m Q hq))

variable (named : ∀ b : B, Central D (f b.val))
  (hc : (ambient S).alg.has (ScalarTerms.graph (f c))) (keep : Preserves D (f c))
include named keep

theorem LocalScalars.isolated (h : LocalScalars D f B)
    (ind : LinearIndependent B (fun i : Fin (n+1) => c ^ i.val)) :
    Isolated D (column (f c) n) := by
  let a := fun i : Index n Unit => c ^ i.1.val
  have independent : LinearIndependent B a :=
    ind.comp Prod.fst (fun _ _ e => Prod.ext e (Subsingleton.elim _ _))
  have comm (i : Index n Unit) (T : Space S →+ Space S) (ht : D.has (ScalarTerms.graph T)) :
      Function.Commute T (f (a i)) := ColumnMinimum.commute (powers keep _) ht
  have e : column (f c) n = (fun i => (f (a i) : Space S →+ Space S)) :=
    funext fun i => (map_pow f c i.1.val).symm
  rw [e]
  intro i s hi T ht
  exact h.isolate split (closed_meets hd cl lin) named comm independent i
    (Subtype.val : s → Index n Unit) (fun j e => hi (e ▸ j.property)) ht

include hc in
theorem LocalScalars.density (h : LocalScalars D f B)
    (ind : LinearIndependent B (fun i : Fin (n+1) => c ^ i.val)) :
    Density D (f c) n :=
  (h.isolated hd cl lin split named keep ind).density hd cl lin split hc keep

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.closed_meets
#print axioms Graviterra.CentralPartition.Isolated.density
#print axioms Graviterra.CentralPartition.LocalScalars.isolated
#print axioms Graviterra.CentralPartition.LocalScalars.density

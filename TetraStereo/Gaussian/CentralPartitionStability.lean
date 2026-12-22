import TetraStereo.Gaussian.CentralPartitionEstimate
import TetraStereo.Gaussian.CentralPartitionCalibration
import TetraStereo.Gaussian.CentralPartitionMarked

/-!
# Graviterra — one attained defect controls every independent power column

The maximum missing scalar mass equals the maximum binary obstruction
loss, independently of the extension used to name the witness domain.
At length n+1 the excess over all old one-input relations is at most n
times this common value. No simple-piece disintegration is required.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarTable ScalarIteration
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)}
  {A : Set (Space S)} {K U : Space S →+ Space S} {q : B → Space S →+ Space S}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ) (split : Events D)
  (named : ∀ b : B, Central D (f b.val))

omit [Module ℚ (Space S)] in
theorem linked_powers {P : Set (Index n Unit → Space S)} :
    Linked f (powersAt c n) (0,()) (list (f c) P) := by
  intro v hv
  rintro ⟨i,⟨⟩⟩
  change f (c ^ i.val) (v (0,())) = v (i,())
  induction i using Fin.induction with
  | zero =>
    rw [Fin.val_zero,pow_zero,map_one]
    rfl
  | succ i ih =>
    rw [Fin.val_succ,pow_succ',map_mul]
    exact (congrArg (f c) ih).trans ((res_zero ..).mp hv.2 (i,())).symm

include hd cl lin

theorem closed_binary : BinaryMeets D := by
  intro J R h
  exact (ColumnMinimum.arity hd cl lin Bool).all
    (fun j => {v : Bool → Space S | R j (v false) (v true)}) h

include split named

theorem Best.potential_le (h : Best D f B A K U q)
    (hc : (ambient S).alg.has (ScalarTerms.graph (f c))) (keep : Preserves D (f c))
    (ind : LinearIndependent B (fun i : Fin (n+1) => c ^ i.val)) :
    potential D (f c) n ≤ (n : ℝ) * (ranked S).G.r (residual q) := by
  obtain ⟨P,hp,m,_,k⟩ := ColumnMinimum.worst hd cl lin hc n Unit
  have top : potential D (f c) n ≤ gain (f c) P := by
    obtain ⟨R,r,e,_⟩ := maximizer hd cl lin hc n
    rw [← e]
    simpa only [ColumnMinimum.cost,neg_sub,gain] using neg_le_neg (m R r)
  have inv : ColumnInvariant.Invariant D P :=
    fun T ht => k T ht (ColumnMinimum.commute keep ht)
  have a : LinearIndependent B (powersAt c n) :=
    ind.comp Prod.fst (fun _ _ e => Prod.ext e (Subsingleton.elim _ _))
  have b := h.estimate (a := powersAt c n) (P := P) (ranks S) hd split named
    (fun i _ t => ColumnMinimum.commute (powers keep i.1.val) t) a lin
    (fun i => powers keep i.1.val hp) hp inv (labeled hc (hd hp))
    (fun _ hv => hv.1) (linked_powers (f := f) (c := c) (P := P))
  apply top.trans
  simpa only [Index,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one,
    Nat.cast_succ,add_sub_cancel_right,gain] using b

theorem stability :
    ∃ d : ℝ,
      IsGreatest {z : ℝ | ∃ T : Space S →+ Space S, Central D T ∧
        z = 1 - ∑' b : B, mass (ranked S) f T b} d ∧
      (∀ L, InAmbient (ambient S) L → Extends L D →
        IsGreatest {z : ℝ | ∃ R A, Blind D L f B R A ∧ z = loss (ranked S) R A} d) ∧
      ∀ c : E, (ambient S).alg.has (ScalarTerms.graph (f c)) → Preserves D (f c) →
        ∀ n, LinearIndependent B (fun i : Fin (n+1) => c ^ i.val) →
          potential D (f c) n ≤ (n : ℝ)*d := by
  have meets : Meets D := closed_meets hd cl lin
  obtain ⟨A,K,U,q,h⟩ := universal_graph hd split meets named (closed_binary hd cl lin)
  have top := h.maximum split meets named (ranks S) hd
  refine ⟨_,top,?_,fun _ hc keep _ ind => h.potential_le hd cl lin split named hc keep ind⟩
  intro L hl inc
  constructor
  · obtain ⟨T,t,e⟩ := top.1
    obtain ⟨R,W,j,a⟩ := realized (ranks S) hd inc split meets named t
    exact ⟨R,W,j,e.trans a.symm⟩
  rintro _ ⟨_,_,b,rfl⟩
  obtain ⟨T,t,a⟩ := b.bound (ranks S) hd hl inc split meets named
  exact a.trans (top.2 ⟨T,t,rfl⟩)

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.linked_powers
#print axioms Graviterra.CentralPartition.closed_binary
#print axioms Graviterra.CentralPartition.Best.potential_le
#print axioms Graviterra.CentralPartition.stability

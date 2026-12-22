import TetraStereo.Gaussian.CentralPartitionBox
import TetraStereo.Gaussian.CentralPartitionStability

/-!
# Graviterra — a large last fibre at every independent length

A greatest maximizing old relation contains the full product on the
universal good summand. Indeed that product costs zero, and submodularity
allows adjoining it because the intersection has nonnegative cost.
This forces a lower bound on the last fibre of one maximizer, not
merely an upper bound on the value of the optimization.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarTable ScalarIteration
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)} {X : Space S →+ Space S}
  {A : Set (Space S)} {K U : Space S →+ Space S} {q : B → Space S →+ Space S}
  {P R : Set (Index n Unit → Space S)}

omit [Module ℚ (Space S)] in
theorem adjoin (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : (ambient S).alg.has P) (hr : (ambient S).alg.has R)
    (z : ColumnMinimum.cost X R = 0) (pos : 0 ≤ ColumnMinimum.cost X (P ∩ R)) :
    ColumnMinimum.cost X (plus P R) ≤ ColumnMinimum.cost X P := by
  have a := ColumnMinimum.combine 1 (fun _ : Unit => (n:ℝ)+1)
    (fun _ => list X (univ : Set (Index n Unit → Space S)))
    (fun _ => by positivity) (fun _ => labeled hx (ambient S).alg.full) hp hr
  have t : ColumnMinimum.cost X (plus P R) + ColumnMinimum.cost X (P ∩ R) ≤
      ColumnMinimum.cost X P + ColumnMinimum.cost X R := by
    simp only [ColumnMinimum.cost_eq]
    exact a
  rw [z,add_zero] at t
  exact (le_add_of_nonneg_right pos).trans t

omit [Module ℚ (Space S)] in
theorem image_fixed (a : Retract D A K) (sub : P ⊆ slab A n) :
    act K (Index n Unit) '' P = P := by
  have e (v) (h : v ∈ P) : act K (Index n Unit) v = v :=
    funext fun i => a.fixes _ (sub h i)
  exact Subset.antisymm (by rintro _ ⟨v,hv,rfl⟩; exact (e v hv).symm ▸ hv)
    (fun v hv => ⟨v,hv,e v hv⟩)

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ) (split : Events D)
  (named : ∀ b : B, Central D (f b.val)) (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : Preserves D (f c))
  (ind : LinearIndependent B (fun i : Fin (n+1) => c ^ i.val))
include hd lin split named hc keep ind

theorem Best.within (h : Best D f B A K U q)
    (hp : D.has P) (inv : ColumnInvariant.Invariant D P) (sub : P ⊆ slab A n) :
    0 ≤ ColumnMinimum.cost (f c) P := by
  have a : LinearIndependent B (powersAt c n) :=
    ind.comp Prod.fst (fun _ _ e => Prod.ext e (Subsingleton.elim _ _))
  have b := h.image (a := powersAt c n) (P := P) (ranks S) hd split named
    (fun i _ t => ColumnMinimum.commute (powers keep i.1.val) t) a lin
    (fun i => powers keep i.1.val hp) hp inv (labeled hc (hd hp))
    (fun _ hv => hv.1) (linked_powers (f := f) (c := c) (P := P))
  have w : list (f c) P ⊆ slab A n := fun _ hv => sub hv.1
  rw [image_fixed h.good w,image_fixed h.good sub] at b
  apply sub_nonneg.mpr
  simpa only [Index,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one,
    Nat.cast_succ] using b

include cl in
theorem Best.peak (h : Best D f B A K U q) :
    ∃ P : Set (Index n Unit → Space S), D.has P ∧ gain (f c) P = potential D (f c) n ∧
      (ranked S).G.r A ≤ rank (fibre P) := by
  obtain ⟨P,hp,m,g,k⟩ := ColumnMinimum.worst hd cl lin hc n Unit
  have r := slab_old h.good.unary n
  have inv : ColumnInvariant.Invariant D (P ∩ slab A n) :=
    fun T t v hv => ⟨k T t (ColumnMinimum.commute keep t) v hv.1,
      slab_inv h.fixed n T t v hv.2⟩
  have e := h.within hd lin split named hc keep ind (D.cap hp r) inv inter_subset_right
  have w := adjoin hc (hd hp) (hd r) (slab_cost hd h.good.unary hc keep n) e
  have j : slab A n ⊆ P := fun v hv =>
    g _ (ScalarMatrixRules.sum lin hp r) w ⟨0,(ambient S).zero (hd hp),v,hv,zero_add v⟩
  refine ⟨P,hp,le_antisymm (le_potential hd cl lin hc hp) ?_,
    slab_fibre hd h.good.unary hp j⟩
  obtain ⟨Q,a,t,_⟩ := maximizer hd cl lin hc n
  rw [← t]
  simpa only [ColumnMinimum.cost,neg_sub,gain] using neg_le_neg (m Q a)

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.adjoin
#print axioms Graviterra.CentralPartition.Best.within
#print axioms Graviterra.CentralPartition.Best.peak

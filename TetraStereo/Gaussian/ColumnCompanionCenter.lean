import TetraStereo.Gaussian.ColumnCompanionInput

/-!
# Graviterra — the new center consists exactly of extension constants

A graph commuting with the old maps expands to an old invariant
matrix graph. Each output row therefore acts through a coefficient
of the extension. Combining the rows with the coordinates of one
recovers a single coefficient for the original map.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function Module ScalarTerms ScalarTable ColumnInvariant
variable {V I J E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {K : Subalgebra B E}
  {b : Basis I B K} [Fintype I]

theorem eval_row [Fintype J] (f : E →+* AddMonoid.End V) (r : J → B) (v : J → K) (x : V) :
    f (∑ j, r j • v j : K).val x = ∑ j, f (r j).val (f (v j).val x) := by
  change f (K.val (∑ j, r j • v j)) x = _
  rw [map_sum,map_sum]
  refine (Shear.OrbitTest.sum_eval (fun j => f (K.val (r j • v j))) Finset.univ x).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  change f ((r j).val * (v j).val) x = _
  rw [map_mul]
  rfl

theorem graph_invariant {T : V →+ V} :
    ColumnInvariant.Invariant D (ScalarTerms.graph T) ↔
      ∀ U : V →+ V, D.has (ScalarTerms.graph U) → Function.Commute T U := by
  constructor
  · exact fun inv U hu x => inv U hu (ScalarLift.pair x (T x)) rfl
  exact fun h U hu v hv => (h U hu _).trans (congrArg U hv)

variable [Module ℚ V] {T : V →+ V} {Q : Set (I × Bool → V)}
  (C : Context H D f (entries b)) (hs : Simple D) (cen : Center D f B)
include C hs cen

theorem center_rows [Nontrivial V] (m : Match H D f (entries b) (ScalarTerms.graph T) Q)
    (inv : ColumnInvariant.Invariant D (ScalarTerms.graph T)) :
    ∃ k : I → K, ∀ i x, f (k i).val x = f (entries b i) (T x) := by
  let L := (graph_free C hs cen m inv).lift (C.inside m.large)
  obtain ⟨A,hA⟩ := L.entries m.large (m.invariant C inv) cen
  let w (p : inputs I) := b p.val.1
  refine ⟨fun i => ∑ p : inputs I, A (i,true) p • w p,fun i x => ?_⟩
  let v := col f (entries b) (ScalarLift.pair x (T x))
  have hv : v ∈ Q := m.sends _ rfl
  have h := congrFun (L.inverse v hv) (i,true)
  rw [hA] at h
  rw [eval_row]
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg (f _)
  change f (entries b p.val.1) x = f (entries b p.val.1) (ScalarLift.pair x (T x) p.val.2)
  rw [input_false]
  rfl

theorem center_scalar (m : Match H D f (entries b) (ScalarTerms.graph T) Q)
    (inv : ColumnInvariant.Invariant D (ScalarTerms.graph T)) : ∃ z : K, T = f z.val := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨0,AddMonoidHom.ext fun _ => Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨k,hk⟩ := center_rows C hs cen m inv
    refine ⟨∑ i, b.repr 1 i • k i,AddMonoidHom.ext fun x => ?_⟩
    have unit := eval_row f (b.repr 1) b (T x)
    rw [b.sum_repr,show (1 : K).val = (1 : E) from rfl,map_one] at unit
    rw [eval_row]
    exact unit.trans (Finset.sum_congr rfl fun i _ =>
      congrArg (f (b.repr 1 i).val) (hk i x).symm)

variable (name : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (arith : ∀ z : K, H.alg.has (ScalarTerms.graph (f z.val)))

include name arith

theorem necessary (hg : (finite D f K).has (ScalarTerms.graph T))
    (comm : ∀ U : V →+ V, D.has (ScalarTerms.graph U) → Function.Commute T U) :
    ∃ z : K, T = f z.val := by
  obtain ⟨_,m,_⟩ := (finite_iff C name arith).mp hg
  exact center_scalar C hs cen m (graph_invariant.mpr comm)

theorem visible_iff [Nontrivial V] (keep : ∀ z : E, Preserves D (f z)) (z : E) :
    (finite D f K).has (ScalarTerms.graph (f z)) ↔ z ∈ K := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := necessary C hs cen name arith h
      (fun _ ht x => (commutes (keep z) ht x).symm)
    have eq : z = a.val := by
      by_contra ne
      have hzero : f (z - a.val) = 0 := by rw [map_sub,ha,sub_self]
      obtain ⟨x,hx⟩ := exists_ne (0 : V)
      exact hx (injective_at f (sub_ne_zero.mpr ne) (by rw [hzero]; rfl))
    exact eq.symm ▸ a.property
  exact fun h => names (f := f) (D := D) (K := K) ⟨z,h⟩

#print axioms eval_row
#print axioms graph_invariant
#print axioms center_rows
#print axioms center_scalar
#print axioms necessary
#print axioms visible_iff

end Graviterra.ColumnCompanion
end

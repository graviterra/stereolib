import TetraStereo.Gaussian.ScalarSingleFormula
import TetraStereo.Gaussian.ScalarPairedLimits

/-!
# Graviterra — closing matched single-operator tests

The two limiting predicates must be approximated by the same sequence
of tests. Their ranks, pairwise distances and inclusions still agree.
Reversing the pair reverses the two interpretations.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set ScalarMeets ScalarTerms ScalarTable ScalarPairs ScalarWitness
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V} {P Q : Pair V I}
  [Fintype I] [Fintype J]

structure Limits (H : Ambient S) (D : Old V) (X Y : V →+ V) (P : Pair V I) : Prop where
  has : ∀ b, H.alg.has (P b)
  approx : ∀ ε : ℝ, 0 < ε → ∃ R, Formula D X Y R ∧ ∀ b, ScalarTable.dist S (P b) (R b) < ε

omit [Fintype I] in
theorem Limits.symm (hp : Limits H D X Y P) : Limits H D Y X (ScalarJoint.flip P) := by
  refine ⟨fun b => hp.has (!b),?_⟩
  intro ε hε
  obtain ⟨R,⟨n,T,ht,a,b⟩,d⟩ := hp.approx ε hε
  exact ⟨ScalarJoint.flip R,⟨n,T,ht,b,a⟩,fun i => d (!i)⟩

variable (T : Ranks H) (h : Match H D X Y)

include h in
theorem Formula.limits (hp : Formula D X Y P) : Limits H D X Y P :=
  ⟨hp.present h,fun _ hε => ⟨P,hp,fun _ => (ScalarTable.dist_self _ _).trans_lt hε⟩⟩

include T h

theorem Limits.conj (hp : Limits H D X Y P) (hq : Limits H D X Y Q) :
    Limits H D X Y (cap P Q) := by
  refine ⟨fun b => H.alg.cap (hp.has b) (hq.has b),?_⟩
  intro ε hε
  obtain ⟨A,ha,da⟩ := hp.approx _ (half_pos hε)
  obtain ⟨B,hb,db⟩ := hq.approx _ (half_pos hε)
  refine ⟨_,ha.conj hb,fun b => ?_⟩
  exact (inter_both T (hp.has b) (hq.has b) (ha.present h b) (hb.present h b)).trans_lt
    (by linarith only [da b,db b])

theorem Limits.sub (f : I → Option J) (hp : Limits H D X Y P) :
    Limits H D X Y (fun b => {v | plug v 0 ∘ f ∈ P b}) := by
  refine ⟨fun b => H.alg.sub f (hp.has b),?_⟩
  intro ε hε
  obtain ⟨A,ha,d⟩ := hp.approx ε hε
  exact ⟨_,ha.sub f,fun b => (sub_dist T f (hp.has b) (ha.present h b)).trans_lt (d b)⟩

theorem Limits.drop {P : Pair V (Option I)} (hp : Limits H D X Y P) :
    Limits H D X Y (forget P) := by
  refine ⟨fun b => H.alg.drop (hp.has b),?_⟩
  intro ε hε
  obtain ⟨A,ha,d⟩ := hp.approx ε hε
  exact ⟨_,ha.drop,fun b => (drop_dist T (hp.has b) (ha.present h b)).trans_lt (d b)⟩

theorem Limits.direction {P : Pair V (Option I)} (hp : Limits H D X Y P) :
    Limits H D X Y (one (fun b => vert (P b))) := by
  let f : Option I → Option Unit := fun i => if i.isSome then none else some ()
  have he (v : Unit → V) : plug v 0 ∘ f = plug (0 : I → V) (v ()) := by
    ext i
    cases i <;> rfl
  have a := hp.sub T h f
  simp only [he] at a
  exact a

private theorem Limits.rank_le (hp : Limits H D X Y P) : S.G.d (P false) ≤ S.G.d (P true) := by
  by_contra! ne
  obtain ⟨R,hr,near⟩ := hp.approx _ (half_pos (sub_pos.mpr ne))
  have l := (ScalarJoint.rank_le T (hp.has false) (hr.present h false)).trans_lt (near false)
  have r := ScalarJoint.rank_le T (hr.present h true) (hp.has true)
  rw [dist_symm] at r
  linarith only [l,r.trans_lt (near true),hr.rank h]

theorem Limits.rank (hp : Limits H D X Y P) : S.G.d (P false) = S.G.d (P true) :=
  le_antisymm (hp.rank_le T h) (hp.symm.rank_le T h.symm)

theorem Limits.distance (hp : Limits H D X Y P) (hq : Limits H D X Y Q) :
    ScalarTable.dist S (P false) (Q false) = ScalarTable.dist S (P true) (Q true) := by
  have t : S.G.d (P false ∩ Q false) = S.G.d (P true ∩ Q true) := (hp.conj T h hq).rank T h
  unfold ScalarTable.dist
  rw [hp.rank T h,hq.rank T h,t]

theorem Limits.unique (hp : Limits H D X Y P) (hq : Limits H D X Y Q)
    (eq : P false = Q false) : P = Q := by
  funext b
  cases b
  · exact eq
  apply dist_zero T (hp.has true) (hq.has true)
  rw [← hp.distance T h hq,eq,ScalarTable.dist_self]

#print axioms Formula.limits
#print axioms Limits.symm
#print axioms Limits.conj
#print axioms Limits.sub
#print axioms Limits.drop
#print axioms Limits.rank
#print axioms Limits.distance
#print axioms Limits.unique

end Graviterra.ScalarSingle
end

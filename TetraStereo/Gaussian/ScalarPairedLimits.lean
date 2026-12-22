import TetraStereo.Gaussian.ScalarArity

/-!
# Graviterra — the rank closure of paired formulas

Rank limits must use the same approximating test in both orientations.
These pairs still form a language and agree in rank, in distance and in
inclusion. The operator implementing them need not have an arithmetic graph.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function ScalarTerms ScalarMeets ScalarWitness ScalarPairs ScalarTable
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {F : Bool → V → V} {P Q : Pair V I}
  {X Y : Set (I → V)} [Fintype I] [Fintype J]

def flip (P : Pair V I) : Pair V I := fun b => P (!b)

lemma turn (hp : term D F P) : term D F (flip P) := by
  obtain ⟨n,R,hr,rfl⟩ := hp
  let f : Sorts I n → Sorts I n := Sum.map id (Prod.map (Option.map Bool.not) id)
  refine ⟨n,_,D.pull f hr,?_⟩
  ext b u
  have eq (w : Fin n → V) : Sum.elim u (triple (F b) (F (!b)) w) ∘ f =
      Sum.elim u (triple (F (!b)) (F (!(!b))) w) := by
    funext i
    rcases i with _|⟨_|(_|_),i⟩ <;> cases b <;> rfl
  simp only [flip,two,see,mem_setOf_eq,eq]

structure Limits (H : Ambient S) (D : Old V) (F : Bool → V → V) (P : Pair V I) : Prop where
  has : ∀ b, H.alg.has (P b)
  approx : ∀ ε : ℝ, 0 < ε → ∃ R, term D F R ∧ ∀ b, ScalarTable.dist S (P b) (R b) < ε

theorem Limits.turn (hp : Limits H D F P) : Limits H D F (flip P) := by
  refine ⟨fun b => hp.has (!b),?_⟩
  intro ε hε
  obtain ⟨R,hr,near⟩ := hp.approx ε hε
  exact ⟨flip R,ScalarJoint.turn hr,fun b => near (!b)⟩

variable (T : Ranks H) (h : Facts H D F)
include h in
lemma basic (hp : term D F P) : Limits H D F P :=
  ⟨present h hp,fun _ hε => ⟨P,hp,fun _ => (dist_self _ _).trans_lt hε⟩⟩

include T in
theorem rank_le (hx : H.alg.has X) (hy : H.alg.has Y) :
    S.G.d X - S.G.d Y ≤ ScalarTable.dist S X Y := by
  unfold ScalarTable.dist
  linarith only [ScalarTable.mono T (H.alg.cap hx hy) hy inter_subset_right]

include T h

theorem Limits.conj (hp : Limits H D F P) (hq : Limits H D F Q) :
    Limits H D F (cap P Q) := by
  refine ⟨fun b => H.alg.cap (hp.has b) (hq.has b),?_⟩
  intro ε hε
  obtain ⟨A,ha,da⟩ := hp.approx _ (half_pos hε)
  obtain ⟨B,hb,db⟩ := hq.approx _ (half_pos hε)
  refine ⟨_,ScalarTerms.conj D F ha hb,fun b => ?_⟩
  exact (inter_both T (hp.has b) (hq.has b) (present h ha b) (present h hb b)).trans_lt
    (by linarith only [da b,db b])

theorem Limits.sub (f : I → Option J) (hp : Limits H D F P) :
    Limits H D F (fun b => {v | plug v 0 ∘ f ∈ P b}) := by
  refine ⟨fun b => H.alg.sub f (hp.has b),?_⟩
  intro ε hε
  obtain ⟨Q,hq,d⟩ := hp.approx ε hε
  exact ⟨_,ScalarTerms.sub D F f hq,fun b =>
    (sub_dist T f (hp.has b) (present h hq b)).trans_lt (d b)⟩

theorem Limits.pull (f : I → J) (hp : Limits H D F P) : Limits H D F (subst f P) :=
  hp.sub T h (some ∘ f)

theorem Limits.drop {R : Pair V (Option I)} (hp : Limits H D F R) :
    Limits H D F (forget R) := by
  refine ⟨fun b => H.alg.drop (hp.has b),?_⟩
  intro ε hε
  obtain ⟨Q,hq,d⟩ := hp.approx ε hε
  exact ⟨_,ScalarTerms.drop D F hq,fun b =>
    (drop_dist T (hp.has b) (present h hq b)).trans_lt (d b)⟩

theorem Limits.direction {R : Pair V (Option I)} (hp : Limits H D F R) :
    Limits H D F (one (fun b => vert (R b))) := by
  let f : Option I → Option Unit := fun i => if i.isSome then none else some ()
  have he (v : Unit → V) : plug v 0 ∘ f = plug (0 : I → V) (v ()) := by
    ext i
    cases i <;> rfl
  have hh := hp.sub T h f
  simp only [he] at hh
  exact hh

theorem Limits.rank (hp : Limits H D F P) (b c : Bool) :
    S.G.d (P b) = S.G.d (P c) := by
  suffices le : ∀ b c, S.G.d (P b) ≤ S.G.d (P c) from le_antisymm (le b c) (le c b)
  intro a d
  by_contra! ne
  obtain ⟨R,hr,near⟩ := hp.approx _ (half_pos (sub_pos.mpr ne))
  have l := (rank_le T (hp.has a) (present h hr a)).trans_lt (near a)
  have r := rank_le T (present h hr d) (hp.has d)
  rw [dist_symm] at r
  linarith only [l,r.trans_lt (near d),term_rank T h a d hr]

theorem Limits.distance (hp : Limits H D F P) (hq : Limits H D F Q) (b c : Bool) :
    ScalarTable.dist S (P b) (Q b) = ScalarTable.dist S (P c) (Q c) := by
  have t : S.G.d (P b ∩ Q b) = S.G.d (P c ∩ Q c) := (hp.conj T h hq).rank T h b c
  unfold ScalarTable.dist
  rw [hp.rank T h b c,hq.rank T h b c,t]

theorem Limits.unique (hp : Limits H D F P) (hq : Limits H D F Q) (b : Bool)
    (eq : P b = Q b) : P = Q := by
  funext c
  apply dist_zero T (hp.has c) (hq.has c)
  rw [hp.distance T h hq c b,eq,ScalarTable.dist_self]

#print axioms turn
#print axioms Limits.conj
#print axioms Limits.sub
#print axioms Limits.drop
#print axioms Limits.rank
#print axioms Limits.distance
#print axioms Limits.unique

end Graviterra.ScalarJoint
end

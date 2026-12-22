import TetraStereo.Gaussian.ScalarJointLanguage
import TetraStereo.Gaussian.ScalarGenerated

/-!
# Graviterra — the least closed diagram containing both graphs

The finite fragment and its rank completion are defined regardless of
whether there is a symmetry. The paired completion maps into that diagram
in either orientation. Completeness supplies the converse on the hats.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function ScalarTerms ScalarMeets ScalarWitness ScalarPairs ScalarTable
variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {F : Bool → V → V}

def finite (D : Old V) (F : Bool → V → V) : Old V where
  has := fun X => ∃ R, term D F R ∧ R false = X
  full := ⟨_,old D F D.full,rfl⟩
  cap := by
    rintro I _ _ _ ⟨P,hp,rfl⟩ ⟨Q,hq,rfl⟩
    exact ⟨_,ScalarTerms.conj D F hp hq,rfl⟩
  sub := by
    rintro I J _ _ f _ ⟨P,hp,rfl⟩
    exact ⟨_,ScalarTerms.sub D F f hp,rfl⟩
  drop := by
    rintro I _ _ ⟨P,hp,rfl⟩
    exact ⟨_,ScalarTerms.drop D F hp,rfl⟩
  diag := ⟨_,old D F D.diag,rfl⟩

theorem includes (F : Bool → V → V) [Fintype I] {X : Set (I → V)} (hx : D.has X) :
    (finite D F).has X := ⟨_,old D F hx,rfl⟩

theorem adjoins (D : Old V) (F : Bool → V → V) (b : Bool) :
    (finite D F).has (ScalarTerms.graph (F b)) := by
  cases b
  · exact ⟨_,(graphs D F).1,rfl⟩
  exact ⟨_,(graphs D F).2,rfl⟩

def Contains (D B : Old V) : Prop :=
  ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P → B.has P

theorem least {B : Old V} (inc : Contains D B) (hg : ∀ b, B.has (ScalarTerms.graph (F b))) :
    Contains (finite D F) B := by
  rintro I _ _ ⟨_,⟨n,R,hr,rfl⟩,rfl⟩
  exact B.observe (inc hr) (hg false) (hg true)

theorem inc (hd : InAmbient H D) (hg : ∀ b, H.alg.has (ScalarTerms.graph (F b))) :
    InAmbient H (finite D F) :=
  least (B := H.alg) hd hg

def Full (H : Ambient S) (D : Old V) (F : Bool → V → V) (X : Set (I → V)) : Prop :=
  H.alg.has X ∧ ScalarClosed.Approximated S (finite D F) X

variable (T : Ranks H) (hd : InAmbient H D) (hg : ∀ b, H.alg.has (ScalarTerms.graph (F b)))

def complete : Old V := ScalarClosed.closure T (inc hd hg)

theorem description (X : Set (I → V)) : (complete T hd hg).has X ↔ Full H D F X :=
  Iff.rfl

theorem closed : ScalarGenerated.Closed H (complete T hd hg) :=
  fun {_} [_] {_} => ScalarClosed.closed T (inc hd hg)

theorem extend : Contains D (complete T hd hg) :=
  fun {_} [_] {_} hp => ScalarClosed.into T (inc hd hg) (includes F hp)

theorem names (b : Bool) : (complete T hd hg).has (ScalarTerms.graph (F b)) :=
  ScalarClosed.into T (inc hd hg) (adjoins D F b)

theorem minimal {B : Old V} (cl : ScalarGenerated.Closed H B) (hi : Contains D B)
    (graphs : ∀ b, B.has (ScalarTerms.graph (F b))) : Contains (complete T hd hg) B := by
  intro J _ P hp
  apply cl hp.1
  intro ε hε
  obtain ⟨Q,hq,d⟩ := hp.2 ε hε
  exact ⟨_,least hi graphs hq,d⟩

theorem Limits.full [Fintype I] {P : Pair V I} (hp : Limits H D F P) (b : Bool) :
    Full H D F (P b) := by
  refine ⟨hp.has b,?_⟩
  intro ε hε
  obtain ⟨R,hr,d⟩ := hp.approx ε hε
  refine ⟨R b,?_,d b⟩
  cases b
  · exact ⟨R,hr,rfl⟩
  exact ⟨flip R,ScalarJoint.turn hr,rfl⟩

#print axioms finite
#print axioms adjoins
#print axioms least
#print axioms closed
#print axioms minimal
#print axioms Limits.full

end Graviterra.ScalarJoint
end

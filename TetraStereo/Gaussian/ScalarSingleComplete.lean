import TetraStereo.Gaussian.ScalarSingleLanguage
import TetraStereo.Gaussian.ScalarJointComplete

/-!
# Graviterra — the least closed diagram adjoining a single graph

Use the existing two-graph completion with both parameters equal. The
finite correspondence between different interpretations is an isometry.
Completeness of the arithmetic rank metric gives every predicate a unique
partner in the other diagram.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Set Function ScalarTerms ScalarTable ScalarPairs

section
open ScalarMeets
variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V}

def Full (H : Ambient S) (D : Old V) (X : V →+ V) (P : Set (I → V)) : Prop :=
  ScalarJoint.Full H D (fun _ => X) P

variable (T : Ranks H) (hd : InAmbient H D) (hx : H.alg.has (ScalarTerms.graph X))

def complete : Old V := ScalarJoint.complete (F := fun _ => X) T hd (fun _ => hx)

theorem description (P : Set (I → V)) : (complete T hd hx).has P ↔ Full H D X P := Iff.rfl

theorem closed : ScalarGenerated.Closed H (complete T hd hx) :=
  ScalarJoint.closed (F := fun _ => X) T hd (fun _ => hx)

theorem extend : ScalarJoint.Contains D (complete T hd hx) :=
  ScalarJoint.extend (F := fun _ => X) T hd (fun _ => hx)

theorem names : (complete T hd hx).has (ScalarTerms.graph X) :=
  ScalarJoint.names (F := fun _ => X) T hd (fun _ => hx) false

theorem minimal {B : Old V} (cl : ScalarGenerated.Closed H B) (hi : ScalarJoint.Contains D B)
    (hg : B.has (ScalarTerms.graph X)) : ScalarJoint.Contains (complete T hd hx) B :=
  ScalarJoint.minimal (F := fun _ => X) T hd (fun _ => hx) cl hi (fun _ => hg)

theorem Limits.full {P : Pair V I} (hp : Limits H D X Y P) : Full H D X (P false) := by
  refine ⟨hp.has false,?_⟩
  intro ε hε
  obtain ⟨A,⟨n,R,hr,a,_⟩,d⟩ := hp.approx ε hε
  exact ⟨A false,⟨two (fun _ => X) R,⟨n,R,hr,rfl⟩,a.symm⟩,d false⟩

end

open Filter Hat
open scoped Topology
attribute [local instance] Hat.rankMetric
variable {S : Hat.System} {D : Old (Space S)} {X Y : Space S →+ Space S}
  {I : Type} [Fintype I] {A : Set (I → Space S)}
  (h : Match (ambient S) D X Y)

include h

theorem partner (ha : Full (ambient S) D X A) :
    ∃! P : Pair (Space S) I, Limits (ambient S) D X Y P ∧ P false = A := by
  have near (n : ℕ) : ∃ P, Formula D X Y P ∧
      ScalarTable.dist (ranked S) A (P false) < tol n := by
    obtain ⟨_,⟨_,⟨m,R,hr,rfl⟩,rfl⟩,e⟩ := ha.2 _ (tol_pos n)
    exact ⟨fun b => if b then see Y Y R else see X X R,⟨m,R,hr,rfl,rfl⟩,e⟩
  choose P hp d using near
  let B : ℕ → Object S I := fun n => ⟨P n true,(hp n).present h true⟩
  have cauchy : CauchySeq B := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tol_zero.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,?_⟩
    intro m hm n hn
    change ScalarTable.dist (ranked S) (P m true) (P n true) < ε
    rw [← (hp m).distance h (hp n)]
    apply (triangle (ranks S) ((hp m).present h false) ha.1 ((hp n).present h false)).trans_lt
    rw [dist_symm]
    linarith only [(d m).trans (hN m hm),(d n).trans (hN n hn)]
  letI := rank_complete S I
  obtain ⟨Z,hz⟩ := cauchySeq_tendsto_of_complete cauchy
  let R : Pair (Space S) I := fun b => if b then Z.val else A
  have hr : Limits (ambient S) D X Y R := by
    refine ⟨?_,?_⟩
    · rintro (_|_)
      · exact ha.1
      exact Z.property
    intro ε hε
    obtain ⟨i,hi,hi'⟩ := ((tol_zero.eventually (gt_mem_nhds hε)).and
      ((Metric.tendsto_nhds.mp hz) ε hε)).exists
    refine ⟨P i,hp i,?_⟩
    rintro (_|_)
    · exact (d i).trans hi
    rw [dist_symm]
    exact hi'
  exact ⟨R,⟨hr,rfl⟩,fun Q hq => hq.1.unique (ranks S) h hr hq.2⟩

theorem full_iff : Full (ambient S) D X A ↔
    ∃ P : Pair (Space S) I, Limits (ambient S) D X Y P ∧ P false = A := by
  constructor
  · exact fun ha => (partner h ha).exists
  rintro ⟨P,hp,rfl⟩
  exact hp.full

#print axioms closed
#print axioms extend
#print axioms names
#print axioms minimal
#print axioms Limits.full
#print axioms partner
#print axioms full_iff

end Graviterra.ScalarSingle
end

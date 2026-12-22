import TetraStereo.Gaussian.ScalarGeneric

/-!
# Graviterra — finite tests for two interpretations of a single graph

A common old predicate is tested with the same operator on both marked
outputs. The two interpretations use X throughout or Y throughout. Thus
one-operator rank agreement already identifies every finite formula in
every arity. No observation involving both operators is needed.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set ScalarMeets ScalarTerms ScalarTable ScalarPairs ScalarWitness

variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V} {n : ℕ}

def Formula (D : Old V) (X Y : V →+ V) (P : Pair V I) : Prop :=
  ∃ (n : ℕ) (R : Set (Sorts I n → V)), D.has R ∧
    P false = see X X R ∧ P true = see Y Y R

structure Match (H : Ambient S) (D : Old V) (X Y : V →+ V) : Prop where
  incl : InAmbient H D
  left : H.alg.has (ScalarTerms.graph X)
  right : H.alg.has (ScalarTerms.graph Y)
  agrees : Agrees S D X Y

theorem Match.symm (h : Match H D X Y) : Match H D Y X :=
  ⟨h.incl,h.right,h.left,Agrees.symm h.agrees⟩

def input : Bool × Fin n → Sorts I n := fun p => .inr (none,p.2)
def output : Bool × Fin n → Sorts I n := fun p => .inr (some p.1,p.2)

theorem response_eq (R : Set (Sorts I n → V)) (X : V →+ V) :
    response R input output Sum.inl X = see X X R := by
  ext u
  constructor
  · rintro ⟨v,⟨hv,he⟩,rfl⟩
    let w : Fin n → V := fun j => v (.inr (none,j))
    have eq : Sum.elim (select Sum.inl v) (triple X X w) = v := by
      funext i
      rcases i with _|⟨_|(_|_),j⟩
      · rfl
      · rfl
      · exact ((res_zero ..).mp he (false,j)).symm
      exact ((res_zero ..).mp he (true,j)).symm
    exact ⟨w,eq.symm ▸ hv⟩
  rintro ⟨w,hw⟩
  refine ⟨_,⟨hw,(res_zero ..).mpr ?_⟩,rfl⟩
  rintro ⟨(_|_),j⟩ <;> rfl

variable {P Q : Pair V I} [Fintype I] [Fintype J]

theorem Formula.fixed {R : Set (I → V)} (h : D.has R) : Formula D X Y (fun _ => R) := by
  refine ⟨0,_,D.pull (Sum.inl : I → Sorts I 0) h,?_,?_⟩ <;>
    exact Set.ext fun _ => ⟨fun hu => ⟨0,hu⟩,fun ⟨_,hu⟩ => hu⟩

theorem Formula.graph (D : Old V) (X Y : V →+ V) : Formula D X Y (graphPair (pairOp X Y)) :=
  ⟨1,_,pin_old D false,(pin_test _ _ false).symm,(pin_test _ _ false).symm⟩

theorem Formula.conj (hp : Formula D X Y P) (hq : Formula D X Y Q) :
    Formula D X Y (cap P Q) := by
  obtain ⟨n,R,hr,a,b⟩ := hp
  obtain ⟨m,T,ht,c,d⟩ := hq
  refine ⟨n+m,_,D.cap (D.pull (weaken (Fin.castAdd m)) hr)
    (D.pull (weaken (Fin.natAdd n)) ht),?_,?_⟩
  · simp only [cap,a,c,merge]
  simp only [cap,b,d,merge]

theorem Formula.sub (f : I → Option J) (hp : Formula D X Y P) :
    Formula D X Y (fun b => {v | plug v 0 ∘ f ∈ P b}) := by
  obtain ⟨n,R,hr,a,b⟩ := hp
  refine ⟨n,_,D.sub (ScalarTerms.along f) hr,?_,?_⟩
  · ext u
    simp only [a,see,mem_setOf_eq,along_apply]
  ext u
  simp only [b,see,mem_setOf_eq,along_apply]

theorem Formula.drop {P : Pair V (Option I)} (hp : Formula D X Y P) :
    Formula D X Y (forget P) := by
  obtain ⟨n,R,hr,a,b⟩ := hp
  refine ⟨n,_,D.drop (D.pull shuffle hr),?_,?_⟩
  · ext u
    simp only [forget,a,see,mem_setOf_eq,shuffle_apply]
    exact exists_comm
  ext u
  simp only [forget,b,see,mem_setOf_eq,shuffle_apply]
  exact exists_comm

variable (h : Match H D X Y)
include h

theorem Formula.present (hp : Formula D X Y P) (b : Bool) : H.alg.has (P b) := by
  obtain ⟨n,R,hr,e,r⟩ := hp
  cases b with
  | false => rw [e]; exact H.alg.observe (h.incl hr) h.left h.left
  | true => rw [r]; exact H.alg.observe (h.incl hr) h.right h.right

theorem Formula.rank (hp : Formula D X Y P) : S.G.d (P false) = S.G.d (P true) := by
  obtain ⟨n,R,hr,a,b⟩ := hp
  have e := h.agrees hr input output Sum.inl
  rw [score,score,response_eq,response_eq] at e
  rwa [a,b]

theorem Formula.distance (hp : Formula D X Y P) (hq : Formula D X Y Q) :
    ScalarTable.dist S (P false) (Q false) = ScalarTable.dist S (P true) (Q true) := by
  have t : S.G.d (P false ∩ Q false) = S.G.d (P true ∩ Q true) := (hp.conj hq).rank h
  unfold ScalarTable.dist
  rw [hp.rank h,hq.rank h,t]

#print axioms response_eq
#print axioms Formula.graph
#print axioms Formula.conj
#print axioms Formula.sub
#print axioms Formula.drop
#print axioms Formula.rank
#print axioms Formula.distance

end Graviterra.ScalarSingle
end

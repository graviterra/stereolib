import TetraStereo.Gaussian.HatExtension
import TetraStereo.Gaussian.ScalarFinite

/-!
# Graviterra — positive types and the commutant of label preservers

A finite tuple has an exact orbit under simultaneous label-preserving
endomorphisms. A vector realizing no proper unary predicate then recovers
the graph of every map in the commutant from a single input-output pair.
The tests can be a restricted sublanguage of the ambient diagram.
-/

noncomputable section
namespace Graviterra.Hat

open Set Cardinal ScalarTerms ScalarLift

variable {V K I : Type} [AddCommGroup V] [Field K] [Module K V]
  {κ : Cardinal.{0}} {W : ScalarMeets.Space V κ}

def EndPreserves (D : Old V) (T : Module.End K V) : Prop :=
  ∀ {J : Type} [Fintype J] {P : Set (J → V)}, D.has P → ∀ x ∈ P, T ∘ x ∈ P

def hull (D : Old V) (x : I → V) : Set (I → V) :=
  {y | ∀ P, D.has P → x ∈ P → y ∈ P}

def meetsOf (D : Old V) (X : Set (I → V)) : Set (I → V) :=
  {y | ∀ P, D.has P → X ⊆ P → y ∈ P}

def IsGeneric (D : Old V) (a : V) : Prop :=
  ∀ b : V, (fun _ : Unit => b) ∈ hull D (fun _ => a)

def CommutesWith (D : Old V) (K : Type) [Field K] [Module K V] (f : V → V) : Prop :=
  ∀ T : Module.End K V, EndPreserves D T → ∀ x, T (f x) = f (T x)

variable (H : Ambient W) (D : Old V) (hsub : InAmbient H D) (hK : WithLinear D K)

include hsub hK in
theorem end_orbit [Fintype I] (x y : I → V) :
    y ∈ hull D x ↔ ∃ T : Module.End K V, EndPreserves D T ∧ T ∘ x = y := by
  constructor
  · intro hy
    let H' : Ambient W := {
      alg := D
      label := fun h => H.label (hsub h)
      zero := fun h => H.zero (hsub h)
      diff := fun h => H.diff (hsub h) }
    let F := fun _ : Bool => (id : V → V)
    have facts : Facts H' D F := by
      refine ⟨?_,?_,?_⟩
      · intro J _ P hp
        exact hp
      · intro b
        exact D.diag
      intro n P _
      rfl
    let B := paired facts
    let M := ScalarPairs.model B false
    have L : LinearLanguage M M K := by
      have h := ScalarPairs.linear B K (lin K facts hK)
      constructor
      · intro a
        obtain ⟨P,hp,_⟩ := h.scalar a
        exact ⟨P,hp,hp⟩
      obtain ⟨P,hp,_⟩ := h.sum
      exact ⟨P,hp,hp⟩
    have good (P : ScalarPairs.Pred B I) : D.has (M.ev P) :=
      present facts (show term D F P.val from P.property) false
    obtain ⟨T,hT,he⟩ := Extension.orbit M L x y (fun P => hy _ (good P))
    refine ⟨T,?_,he⟩
    intro J _ P hp u hu
    let p : ScalarPairs.Pred B J := ⟨fun _ => P,fun [_] => old D F hp⟩
    exact hT p u hu
  rintro ⟨T,hT,rfl⟩ P hp hx
  exact hT hp x hx

include hsub hK in
theorem generic_graph (a : V) (ha : IsGeneric D a) (f : V → V) :
    CommutesWith D K f ↔ graph f = hull D (pair a (f a)) := by
  constructor
  · intro hc
    apply Set.Subset.antisymm
    · intro u hu
      obtain ⟨T,hT,he⟩ := (end_orbit H D hsub hK _ _).mp (ha (u false))
      have h₀ : T a = u false := congrFun he ()
      have h₁ : T (f a) = u true := (hc T hT a).trans ((congrArg f h₀).trans hu)
      exact (end_orbit H D hsub hK _ _).mpr ⟨T,hT,funext (by rintro (_|_); exact h₀; exact h₁)⟩
    intro u hu
    obtain ⟨T,hT,rfl⟩ := (end_orbit H D hsub hK _ _).mp hu
    exact (hc T hT a).symm
  intro he T hT x
  have hx : pair x (f x) ∈ graph f := rfl
  rw [he] at hx
  have ht : T ∘ pair x (f x) ∈ graph f := by
    rw [he]
    exact fun P hp hu => hT hp _ (hx _ hp hu)
  exact Eq.symm ht

include hsub hK in
theorem commutes_iff_meets (a : V) (ha : IsGeneric D a) (f : V → V) :
    CommutesWith D K f ↔ graph f = meetsOf D (graph f) := by
  constructor
  · intro hc
    apply Set.Subset.antisymm
    · exact fun _ hx _ _ hp => hp hx
    intro u hu
    rw [(generic_graph H D hsub hK a ha f).mp hc]
    exact fun P hp hx => hu _ hp (by
      rw [(generic_graph H D hsub hK a ha f).mp hc]
      exact fun _ hv => hv _ hp hx)
  intro he T hT x
  have hx : pair x (f x) ∈ graph f := rfl
  have ht : T ∘ pair x (f x) ∈ graph f := by
    rw [he]
    exact fun _ hp hs => hT hp _ (hs hx)
  exact Eq.symm ht

#print axioms end_orbit
#print axioms generic_graph
#print axioms commutes_iff_meets

end Graviterra.Hat

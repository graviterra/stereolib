import TetraStereo.Gaussian.ScalarMeets
import TetraStereo.Gaussian.ScalarExchange

/-!
# Graviterra — building two matching models from finite predicates

The predicates are pairs of concrete subsets of powers of the same space.
The only comparison needed between the sides is equality of ranks for
unary tests. The other hypotheses are the usual closure rules for a
positive primitive language and the arithmetic geometry.
-/

noncomputable section
namespace Graviterra.ScalarPairs

open Set Function Cardinal ScalarWitness ScalarFibres ScalarMeets ScalarLift
open scoped Cardinal

variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}

abbrev Pair (V I : Type) := Bool → Set (I → V)

def subst (f : I → J) (P : Pair V I) : Pair V J := fun b => {u | u ∘ f ∈ P b}

def forget (P : Pair V (Option I)) : Pair V I := fun b => {u | ∃ v, plug u v ∈ P b}

def cap (P Q : Pair V I) : Pair V I := fun b => P b ∩ Q b

def graphPair (F : Bool → V → V) : Pair V Bool :=
  fun b => {u | F b (u false) = u true}

def plusPair (V : Type) [AddCommGroup V] : Pair V (Option Bool) :=
  fun _ => {u | u (some false) + u (some true) = u none}

structure System (S : Space V κ) where
  basis : Basis S
  term : {I : Type} → Pair V I → Prop
  full : ∀ {I : Type} [Fintype I], term (fun _ => (univ : Set (I → V)))
  conj : ∀ {I : Type} [Fintype I] {P Q : Pair V I}, term P → term Q → term (cap P Q)
  pull : ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → J) {P : Pair V I},
    term P → term (subst f P)
  drop : ∀ {I : Type} [Fintype I] {P : Pair V (Option I)}, term P → term (forget P)
  direction : ∀ {I : Type} [Fintype I] {P : Pair V (Option I)},
    term P → basis.test (fun b => vert (P b))
  label : ∀ {I : Type} [Fintype I] {P : Pair V I}, term P → ∀ b, S.G.label (P b)
  zero : ∀ {I : Type} [Fintype I] {P : Pair V I}, term P → ∀ b, 0 ∈ P b
  add : ∀ {I : Type} [Fintype I] {P : Pair V I}, term P → ∀ b {u v}, u ∈ P b → v ∈ P b → u + v ∈ P b
  diff : ∀ {I : Type} [Fintype I] {P : Pair V I}, term P → ∀ b {u v}, u ∈ P b → v ∈ P b → u - v ∈ P b

variable (D : System S)

def Pred (I : Type) := {P : Pair V I // ∀ [Fintype I], D.term P}

open scoped Classical in
def pull (f : I → J) (P : Pred D I) : Pred D J :=
  if h : Finite I then
    ⟨subst f P.val, by
      letI := Fintype.ofFinite I
      exact fun [_] => D.pull f P.property⟩
  else ⟨fun _ => univ, fun [_] => D.full⟩

def lang : Language where
  Pred := Pred D
  Unary := Set (Atom D.basis)
  order := fun A B => atSide D.basis false A ⊆ atSide D.basis false B
  infs A := ⋃₀ A
  direction P := named D.basis (fun b => vert (P.val b))
  full := ⟨fun _ => univ, fun [_] => D.full⟩
  both P Q := ⟨cap P.val Q.val, fun [_] => D.conj P.property Q.property⟩
  pull f P := pull D f P
  drop P := ⟨forget P.val, fun [_] => D.drop P.property⟩

def model (b : Bool) : Model (lang D) V κ where
  G := S.G
  sub := atSide D.basis b
  ev P := P.val b
  ordered A B := ScalarMeets.ordered D.basis A B false b
  meets := meet_side D.basis b
  unary := at_unary D.basis b
  label P := D.label P.property b
  zero P := D.zero P.property b
  add P := D.add P.property b
  diff P := D.diff P.property b
  direction P := named_side D.basis (D.direction P.property) b
  full := rfl
  both _ _ := rfl
  pull := by
    intro I J _ _ f P u
    change u ∈ (pull D f P).val b ↔ u ∘ f ∈ P.val b
    rw [pull, dif_pos (inferInstance : Finite I)]
    rfl
  drop _ _ := Iff.rfl
  compact := ScalarMeets.compact D.basis b

lemma graph {F : Bool → V → V} (h : D.term (graphPair F)) :
    Named (model D false) (model D true) (F false) (F true) :=
  ⟨⟨graphPair F, fun [_] => h⟩, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

variable (K : Type) [Field K] [Module K V]

structure Linear : Prop where
  scalar : ∀ a : K, D.term (graphPair (fun _ => (a • ·)))
  add : D.term (plusPair V)

lemma linear (h : Linear D K) : LinearLanguage (model D false) (model D true) K :=
  ⟨fun a => graph D (h.scalar a), ⟨⟨plusPair V, fun [_] => h.add⟩,
    fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩

theorem implement (h : Linear D K) (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ) :
    ∃ g : V ≃ₗ[K] V, ∀ {I : Type} [Fintype I] {P : Pair V I}, D.term P →
      ∀ u : I → V, u ∈ P false ↔ g ∘ u ∈ P true := by
  obtain ⟨g,hg,_⟩ := ScalarLift.lift _ _ K (linear D K h) hκ size
    (fun _ : Empty => id) (fun _ : Empty => id) (fun a => a.elim)
  exact ⟨g,fun {_} [_] {P} hp => hg ⟨P,fun [_] => hp⟩⟩

open ScalarExchange in
theorem exchange (h : Linear D K) (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ)
    (F : J → Bool → V → V) (fwd : ∀ j, D.term (graphPair (F j)))
    (rev : ∀ j, D.term (graphPair (F j ∘ Bool.not))) :
    ∃ g : (V × V) ≃ₗ[K] (V × V), Involutive g ∧
      (∀ j x, g (double (F j false) x) = double (F j true) (g x)) ∧
      (∀ j x, g (double (F j true) x) = double (F j false) (g x)) ∧
      ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.term (fun _ => P) →
        ∀ v, onBoth P v ↔ onBoth P (g ∘ v) := by
  obtain ⟨g,hi,h₁,h₂,hg⟩ := ScalarExchange.exchange _ _ (linear D K h) hκ size
    (fun j => F j false) (fun j => F j true) (fun j => graph D (fwd j))
    (fun j => graph D (rev j))
  exact ⟨g,hi,h₁,h₂,fun {_} [_] {P} hp => hg ⟨fun _ => P,fun [_] => hp⟩ rfl⟩

#print axioms model
#print axioms implement
#print axioms exchange

end Graviterra.ScalarPairs
end

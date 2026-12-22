import TetraStereo.Gaussian.ScalarTerms
import Mathlib.Data.Set.Countable

/-!
# Graviterra — countability of the positive primitive diagram

Predicates start at a countable collection, possibly of different arities.
At each depth only conjunction and one-coordinate existential projection
are needed. Substitution, including assignment of zero, pushes through
both constructors without increasing depth. All finite arities are
covered, with no choice of a skeleton for the finite types.
-/

noncomputable section
namespace Graviterra.ScalarSyntax

open Set Function ScalarWitness ScalarTerms
variable {V I J K : Type} [AddCommGroup V]

def sub (f : I → Option J) (P : Set (I → V)) :=
  {v : J → V | plug v 0 ∘ f ∈ P}

def drop (P : Set (Option I → V)) := {u | ∃ v, plug u v ∈ P}

def push (f : I → Option J) : Option I → Option (Option J)
  | none => some none
  | some i => (f i).map some

theorem sub_sub (f : I → Option J) (g : J → Option K) (P : Set (I → V)) :
    sub g (sub f P) = sub (fun i => (f i).bind g) P := by
  ext u
  have e : plug (plug u 0 ∘ g) 0 ∘ f = plug u 0 ∘ (fun i => (f i).bind g) := by
    funext i
    cases h : f i <;> simp [h,plug]
  simp only [sub,mem_setOf_eq,e]

theorem sub_drop (f : I → Option J) (P : Set (Option I → V)) :
    sub f (drop P) = drop (sub (push f) P) := by
  ext u
  have e (v : V) : plug (plug u 0 ∘ f) v = plug (plug u v) 0 ∘ push f := by
    funext i
    cases i with
    | none => rfl
    | some i => cases h : f i <;> simp [h,plug,push]
  simp only [sub,drop,mem_setOf_eq,e]

/-- A list of predicates with a countable index set and finite arities. -/
structure ListOf (V : Type) where
  index : Type
  [small : Countable index]
  sort : index → Type
  [fin : ∀ a, Fintype (sort a)]
  pred : ∀ a, Set (sort a → V)

attribute [instance] ListOf.small ListOf.fin

variable (L : ListOf V)

def atoms (I : Type) : Set (Set (I → V)) :=
  insert univ (⋃ a : L.index, range fun f : L.sort a → Option I => sub f (L.pred a))

def next (A : Set (Set (I → V))) (B : Set (Set (Option I → V))) : Set (Set (I → V)) :=
  A ∪ range (fun p : A × A => p.1.val ∩ p.2.val) ∪ (drop '' B)

def levels : ℕ → (I : Type) → Set (Set (I → V))
  | 0,I => atoms L I
  | n+1,I => next (levels n I) (levels n (Option I))

def finite (I : Type) := ⋃ n, levels L n I

lemma sub_mem (f : I → Option J) (n : ℕ) {P : Set (I → V)} (h : P ∈ levels L n I) :
    sub f P ∈ levels L n J := by
  induction n generalizing I J with
  | zero =>
    rcases h with (rfl|hp)
    · exact Or.inl rfl
    obtain ⟨a,⟨g,rfl⟩⟩ := mem_iUnion.mp hp
    exact Or.inr (mem_iUnion.mpr ⟨a,_,(sub_sub g f _).symm⟩)
  | succ n ih =>
    rcases h with ((h|⟨⟨p,q⟩,rfl⟩)|⟨R,hr,rfl⟩)
    · exact Or.inl (Or.inl (ih f h))
    · exact Or.inl (Or.inr ⟨(⟨_,ih f p.property⟩,⟨_,ih f q.property⟩),rfl⟩)
    exact Or.inr ⟨_,ih (push f) hr,(sub_drop f _).symm⟩

lemma levels_mono (I : Type) : Monotone (fun n => levels L n I) :=
  monotone_nat_of_le_succ fun _ _ hp => Or.inl (Or.inl hp)

lemma level_countable (n : ℕ) (I : Type) [Fintype I] : (levels L n I).Countable := by
  classical
  induction n generalizing I with
  | zero =>
    exact (countable_iUnion (fun a => countable_range
      (fun f : L.sort a → Option I => sub f (L.pred a)))).insert _
  | succ n ih =>
    letI : Countable (levels L n I) := (ih I).to_subtype
    exact ((ih I).union (countable_range _)).union ((ih (Option I)).image _)

theorem finite_countable (I : Type) [Fintype I] : (finite L I).Countable :=
  countable_iUnion (fun n => level_countable L n I)

lemma pred_mem (a : L.index) : L.pred a ∈ finite L (L.sort a) :=
  mem_iUnion.mpr ⟨0,Or.inr (mem_iUnion.mpr ⟨a,some,rfl⟩)⟩

def diagram (hd : {u : Bool → V | u false = u true} ∈ finite L Bool) : Old V where
  has := fun {I} P => P ∈ finite L I
  full := mem_iUnion.mpr ⟨0,Or.inl rfl⟩
  cap := by
    intro I _ P Q hp hq
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    obtain ⟨m,hm⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨max n m + 1, Or.inl (Or.inr
      ⟨(⟨_,levels_mono L I (le_max_left _ m) hn⟩,
        ⟨_,levels_mono L I (le_max_right n _) hm⟩),rfl⟩)⟩
  sub := by
    intro I J _ _ f P h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨n,sub_mem L f n hn⟩
  drop := by
    intro I _ P hp
    obtain ⟨n,h⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨n+1,Or.inr ⟨P,h,rfl⟩⟩
  diag := hd

theorem generated (D : Old V) (incl : ∀ a, D.has (L.pred a))
    [Fintype I] {P : Set (I → V)} (h : P ∈ finite L I) : D.has P := by
  obtain ⟨n,hp⟩ := mem_iUnion.mp h
  clear h
  induction n generalizing I with
  | zero =>
    rcases hp with (rfl|h)
    · exact D.full
    obtain ⟨a,⟨f,rfl⟩⟩ := mem_iUnion.mp h
    exact D.sub f (incl a)
  | succ n ih =>
    rcases hp with ((h|⟨⟨p,q⟩,rfl⟩)|⟨Q,hq,rfl⟩)
    · exact ih h
    · exact D.cap (ih p.property) (ih q.property)
    exact D.drop (ih hq)

#print axioms finite_countable
#print axioms diagram
#print axioms generated

end Graviterra.ScalarSyntax
end

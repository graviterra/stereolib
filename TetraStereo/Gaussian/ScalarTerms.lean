import TetraStereo.Gaussian.ScalarPairs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Graviterra — simultaneous normal form for two operator graphs

Every predicate is represented by one old predicate and finitely many
witnesses. Each witness has three entries for its input and the two
outputs in a chosen orientation. Unused outputs impose no restriction.
The proofs implement closure under conjunction, coordinate substitution
including zero, and projection. In particular all first-order tests
needed in the simultaneous lifting proof are in this normal form.
-/

noncomputable section
namespace Graviterra.ScalarTerms

open ScalarWitness ScalarPairs Set Function
variable {V I J : Type} [AddCommGroup V] {n m : ℕ}

abbrev Mark (n : ℕ) := Option Bool × Fin n
abbrev Sorts (I : Type) (n : ℕ) := I ⊕ Mark n

/-- The laws needed of the old parameters. -/
structure Old (V : Type) [AddCommGroup V] where
  has : {I : Type} → Set (I → V) → Prop
  full : ∀ {I : Type} [Fintype I], has (univ : Set (I → V))
  cap : ∀ {I : Type} [Fintype I] {P Q : Set (I → V)}, has P → has Q → has (P ∩ Q)
  sub : ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → Option J)
    {P : Set (I → V)}, has P → has {v : J → V | plug v 0 ∘ f ∈ P}
  drop : ∀ {I : Type} [Fintype I] {P : Set (Option I → V)}, has P →
    has {u | ∃ v, plug u v ∈ P}
  diag : has {u : Bool → V | u false = u true}

variable (D : Old V)

lemma Old.pull [Fintype I] [Fintype J] (f : I → J)
    {P : Set (I → V)} (h : D.has P) : D.has {v : J → V | v ∘ f ∈ P} :=
  D.sub (some ∘ f) h

def triple (X Y : V → V) (w : Fin n → V) : Mark n → V
  | (none,i) => w i
  | (some false,i) => X (w i)
  | (some true,i) => Y (w i)

def see (X Y : V → V) (P : Set (Sorts I n → V)) : Set (I → V) :=
  {u | ∃ w, Sum.elim u (triple X Y w) ∈ P}

def two (F : Bool → V → V) (P : Set (Sorts I n → V)) : Pair V I :=
  fun b => see (F b) (F (!b)) P

variable (F : Bool → V → V)

def term (R : Pair V I) : Prop :=
  ∃ (n : ℕ) (P : Set (Sorts I n → V)), D.has P ∧ R = two F P

lemma old [Fintype I] {P : Set (I → V)} (h : D.has P) : term D F (fun _ => P) := by
  refine ⟨0,_,D.pull (Sum.inl : I → Sorts I 0) h,?_⟩
  ext b u
  exact ⟨fun hu => ⟨0,hu⟩,fun ⟨_,hu⟩ => hu⟩

def along (f : I → Option J) : Sorts I n → Option (Sorts J n)
  | .inl i => (f i).map Sum.inl
  | .inr i => some (.inr i)

lemma along_apply (f : I → Option J) (u : J → V) (v : Mark n → V) :
    plug (Sum.elim u v) 0 ∘ along f = Sum.elim (plug u 0 ∘ f) v := by
  funext i
  rcases i with i|i
  · cases h : f i <;> simp [along, h, plug]
  rfl

lemma sub [Fintype I] [Fintype J] (f : I → Option J) {R : Pair V I} (h : term D F R) :
    term D F (fun b => {v | plug v 0 ∘ f ∈ R b}) := by
  obtain ⟨n,P,hp,rfl⟩ := h
  refine ⟨n,_,D.sub (along f) hp,?_⟩
  ext b u
  simp only [two, see, mem_setOf_eq, along_apply]

lemma pull [Fintype I] [Fintype J] (f : I → J) {R : Pair V I} (h : term D F R) :
    term D F (subst f R) :=
  sub D F (some ∘ f) h

def weaken (f : Fin n → Fin m) : Sorts I n → Sorts I m :=
  Sum.map id (Prod.map id f)

omit [AddCommGroup V] in
lemma weaken_apply (X Y : V → V) (u : I → V) (w : Fin m → V) (f : Fin n → Fin m) :
    Sum.elim u (triple X Y w) ∘ weaken f = Sum.elim u (triple X Y (w ∘ f)) := by
  funext i
  rcases i with _|⟨_|(_|_),_⟩ <;> rfl

omit [AddCommGroup V] in
lemma merge (X Y : V → V) (P : Set (Sorts I n → V)) (Q : Set (Sorts I m → V)) :
    see X Y P ∩ see X Y Q = see X Y
      ({u : Sorts I (n+m) → V | u ∘ weaken (Fin.castAdd m) ∈ P} ∩
       {u | u ∘ weaken (Fin.natAdd n) ∈ Q}) := by
  ext u
  simp only [see, mem_inter_iff, mem_setOf_eq, weaken_apply]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    let w := Sum.elim a b ∘ (finSumFinEquiv (m := n) (n := m)).symm
    have h₁ : w ∘ Fin.castAdd m = a := by ext i; simp [w]
    have h₂ : w ∘ Fin.natAdd n = b := by ext i; simp [w]
    exact ⟨w,by rw [h₁,h₂]; exact ⟨ha,hb⟩⟩
  exact fun ⟨w,h₁,h₂⟩ => ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩

lemma conj [Fintype I] {R R' : Pair V I} (h : term D F R) (h' : term D F R') :
    term D F (cap R R') := by
  obtain ⟨n,P,hp,rfl⟩ := h
  obtain ⟨m,Q,hq,rfl⟩ := h'
  exact ⟨n+m,_,D.cap (D.pull (weaken (Fin.castAdd m)) hp)
    (D.pull (weaken (Fin.natAdd n)) hq), funext fun _ => merge _ _ _ _⟩

def shuffle : Sorts (Option I) n → Option (Sorts I n)
  | .inl none => none
  | .inl (some i) => some (.inl i)
  | .inr j => some (.inr j)

omit [AddCommGroup V] in
lemma shuffle_apply (u : I → V) (v : Mark n → V) (a : V) :
    plug (Sum.elim u v) a ∘ shuffle = Sum.elim (plug u a) v := by
  funext i
  rcases i with (_|_)|_ <;> rfl

lemma drop [Fintype I] {R : Pair V (Option I)} (h : term D F R) :
    term D F (forget R) := by
  obtain ⟨n,P,hp,rfl⟩ := h
  refine ⟨n,_,D.drop (D.pull shuffle hp),?_⟩
  ext b u
  simp only [forget, two, see, mem_setOf_eq, shuffle_apply]
  exact exists_comm

def one (P : Bool → Set V) : Pair V Unit := fun b => {v | v () ∈ P b}

lemma direction [Fintype I] {R : Pair V (Option I)} (h : term D F R) :
    term D F (one (fun b => vert (R b))) := by
  let f : Option I → Option Unit := fun i => if i.isSome then none else some ()
  have he (v : Unit → V) : plug v 0 ∘ f = plug (0 : I → V) (v ()) := by
    ext i
    cases i <;> rfl
  have hh := sub D F f h
  simp only [he] at hh
  exact hh

def pins (b : Bool) : Set (Sorts Bool 1 → V) :=
  {v | v (.inl false) = v (.inr (none,0))} ∩ {v | v (.inr (some b,0)) = v (.inl true)}

lemma pin_old (b : Bool) : D.has (pins (V := V) b) := by
  let x : Bool → Sorts Bool 1 := fun i => if i then .inr (none,0) else .inl false
  let y : Bool → Sorts Bool 1 := fun i => if i then .inl true else .inr (some b,0)
  exact D.cap (D.pull x D.diag) (D.pull y D.diag)

omit [AddCommGroup V] in
lemma pin_test (X Y : V → V) (b : Bool) :
    see X Y (pins b) = {u | (if b then Y else X) (u false) = u true} := by
  ext u
  cases b <;> simp only [see, pins, mem_setOf_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr,
    triple, Bool.false_eq_true, ↓reduceIte] <;> constructor
  · rintro ⟨w,h,h'⟩
    rwa [h]
  · intro h
    exact ⟨fun _ => u false,rfl,h⟩
  · rintro ⟨w,h,h'⟩
    rwa [h]
  · intro h
    exact ⟨fun _ => u false,rfl,h⟩

theorem graphs : term D F (graphPair F) ∧ term D F (graphPair (F ∘ Bool.not)) :=
  ⟨⟨1,_,pin_old D false,funext fun _ => (pin_test _ _ false).symm⟩,
   ⟨1,_,pin_old D true,funext fun _ => (pin_test _ _ true).symm⟩⟩

#print axioms conj
#print axioms drop
#print axioms direction
#print axioms graphs

end Graviterra.ScalarTerms
end

import TetraStereo.Gaussian.ScalarTerms

/-!
# Graviterra — evaluating normal forms by old diagram operations

One-coordinate existential projection gives projection past an arbitrary
finite block of coordinates. A test with any finite number of uses of two
operator graphs therefore lies in every diagram containing its parameters.
-/

noncomputable section
namespace Graviterra.ScalarTerms

open Set Function ScalarWitness
variable {I J V : Type} [AddCommGroup V] {n : ℕ}

def pop : I ⊕ Option J → Option (I ⊕ J)
  | .inl i => some (.inl i)
  | .inr none => none
  | .inr (some j) => some (.inr j)

omit [AddCommGroup V] in
lemma pop_apply (u : I → V) (v : J → V) (a : V) :
    plug (Sum.elim u v) a ∘ pop = Sum.elim u (plug v a) := by
  funext i
  rcases i with _|(_|_) <;> rfl

variable (D : Old V)

lemma Old.project [Fintype I] [Fintype J] {P : Set (I ⊕ J → V)} (h : D.has P) :
    D.has {u | ∃ v, Sum.elim u v ∈ P} := by
  revert P
  refine Fintype.induction_empty_option
    (P := fun J [_] => ∀ {P : Set (I ⊕ J → V)}, D.has P → D.has {u | ∃ v, Sum.elim u v ∈ P})
    ?_ ?_ ?_ J
  · intro A B _ e ih P hp
    letI := Fintype.ofEquiv B e.symm
    have hh := ih (D.pull (Sum.map id e.symm) hp)
    convert hh using 1
    ext u
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨v,hv⟩
      refine ⟨v ∘ e,?_⟩
      have eq : Sum.elim u (v ∘ e) ∘ Sum.map id e.symm = Sum.elim u v := by
        funext i
        cases i <;> simp
      rwa [eq]
    · rintro ⟨w,hw⟩
      refine ⟨w ∘ e.symm,?_⟩
      have eq : Sum.elim u w ∘ Sum.map id e.symm = Sum.elim u (w ∘ e.symm) := by
        funext i
        cases i <;> rfl
      rwa [eq] at hw
  · intro P hp
    let f : I ⊕ PEmpty → I := Sum.elim id PEmpty.elim
    convert D.pull f hp using 1
    ext u
    simp only [mem_setOf_eq]
    have eq (w : PEmpty → V) : Sum.elim u w = u ∘ f := by
      funext i
      rcases i with _|i
      · rfl
      exact i.elim
    exact ⟨fun ⟨w,hw⟩ => eq w ▸ hw, fun hu => ⟨0, by rw [eq]; exact hu⟩⟩
  · intro A _ ih P hp
    have hh := ih (D.drop (D.pull pop hp))
    convert hh using 1
    ext u
    simp only [mem_setOf_eq, pop_apply]
    constructor
    · rintro ⟨w,hw⟩
      have eq : plug (w ∘ some) (w none) = w := by funext i; cases i <;> rfl
      exact ⟨w ∘ some,w none,by rwa [eq]⟩
    exact fun ⟨w,a,ha⟩ => ⟨_,ha⟩

lemma Old.all [Fintype I] [Fintype J] (P : J → Set (I → V)) (h : ∀ i, D.has (P i)) :
    D.has {u | ∀ i, u ∈ P i} := by
  classical
  have aux (s : Finset J) : D.has {u | ∀ i ∈ s, u ∈ P i} := by
    induction s using Finset.induction_on with
    | empty => simpa using D.full (I := I)
    | @insert i s _ ih =>
      have eq : {u | ∀ j ∈ insert i s, u ∈ P j} = P i ∩ {u | ∀ j ∈ s, u ∈ P j} := by
        ext
        simp
      rw [eq]
      exact D.cap (h i) ih
  simpa using aux Finset.univ

def graph (X : V → V) : Set (Bool → V) := {u | X (u false) = u true}

def testAt (X : V → V) (b : Bool) : Set (Sorts I n → V) :=
  {u | ∀ i, X (u (.inr (none,i))) = u (.inr (some b,i))}

lemma Old.test [Fintype I] {X : V → V} (hx : D.has (graph X)) (b : Bool) :
    D.has (testAt (I := I) (n := n) X b) := by
  let f (i : Fin n) : Bool → Sorts I n := fun j =>
    .inr (if j then some b else none,i)
  exact D.all (fun i => {u | u ∘ f i ∈ graph X}) (fun i => D.pull (f i) hx)

omit [AddCommGroup V] in
theorem see_eq (X Y : V → V) (P : Set (Sorts I n → V)) :
    see X Y P = {u | ∃ v, Sum.elim u v ∈ P ∩ (testAt X false ∩ testAt Y true)} := by
  ext u
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨triple X Y w,hw,fun _ => rfl,fun _ => rfl⟩
  rintro ⟨v,hv,hx,hy⟩
  let w := fun i => v (none,i)
  have eq : triple X Y w = v := by
    funext p
    rcases p with ⟨_|(_|_),i⟩
    · rfl
    · exact hx i
    · exact hy i
  exact ⟨w,by rwa [eq]⟩

theorem Old.observe [Fintype I] {P : Set (Sorts I n → V)} (hp : D.has P)
    {X Y : V → V} (hx : D.has (graph X)) (hy : D.has (graph Y)) :
    D.has (see X Y P) := by
  rw [see_eq]
  exact D.project (D.cap hp (D.cap (D.test hx false) (D.test hy true)))

#print axioms Old.project
#print axioms Old.observe
#print axioms see_eq

end Graviterra.ScalarTerms
end

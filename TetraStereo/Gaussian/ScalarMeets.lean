import TetraStereo.Gaussian.ScalarFibres

/-!
# Graviterra — equal finite ranks determine the order of all unary meets

For an interpretation on each of two sides we assume equality of rank
only on a family closed under finite conjunction. The family of predicates
need not be countable. The missing infinitary comparison in the lifting
argument follows from continuity of unary ranks at intersections.
-/

noncomputable section
namespace Graviterra.ScalarMeets

open Set Cardinal ScalarWitness ScalarFibres

variable {V : Type} [AddCommGroup V] {κ : Cardinal.{0}}

/-- Continuity from above expressed without choosing a cofinal sequence. -/
def InfBound (G : Geometry V κ) : Prop :=
  ∀ {ι : Type} (P : ι → Set V), (∀ i, G.unary (P i)) → ∀ b : ℝ,
    (∀ s : Finset ι, b ≤ G.r {v | ∀ i ∈ s, v ∈ P i}) → b ≤ G.r {v | ∀ i, v ∈ P i}

structure Space (V : Type) [AddCommGroup V] (κ : Cardinal.{0}) where
  G : Geometry V κ
  infBound : InfBound G
  compact : CosetCompact (fun L : {L : Set V // G.unary L} => L.val)

variable (S : Space V κ)

structure Basis where
  test : (Bool → Set V) → Prop
  unary : ∀ {P}, test P → ∀ b, S.G.unary (P b)
  rank : ∀ {P}, test P → ∀ b c, S.G.r (P b) = S.G.r (P c)
  full : test (fun _ => univ)
  conj : ∀ {P Q}, test P → test Q → test (fun b => P b ∩ Q b)

lemma mono {P Q : Set V} (hp : S.G.unary P) (hq : S.G.unary Q) (h : P ⊆ Q) :
    S.G.r P ≤ S.G.r Q := by
  by_cases he : P = Q
  · rw [he]
  exact (S.G.strict hp hq h he).le

lemma all_unary {ι : Type} (P : ι → Set V) (h : ∀ i, S.G.unary (P i)) :
    S.G.unary {v | ∀ i, v ∈ P i} := by
  have he : {v | ∀ i, v ∈ P i} = ⋂₀ range P := by ext; simp
  rw [he]
  exact S.G.infs _ (by rintro _ ⟨i,rfl⟩; exact h i)

variable {S} (B : Basis S)

def Atom := {P : Bool → Set V // B.test P}

def atSide (b : Bool) (A : Set (Atom B)) : Set V :=
  {v | ∀ P : A, v ∈ P.val.val b}

lemma at_unary (b : Bool) (A : Set (Atom B)) : S.G.unary (atSide B b A) :=
  all_unary S (fun P : A => P.val.val b) fun P => B.unary P.val.property b

lemma atom_test {ι : Type} (P : ι → Atom B) (s : Finset ι) :
    B.test (fun b => {v | ∀ i ∈ s, v ∈ (P i).val b}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.full
  | @insert i s _ ih =>
    have he : (fun b => {v | ∀ j ∈ insert i s, v ∈ (P j).val b}) =
        fun b => (P i).val b ∩ {v | ∀ j ∈ s, v ∈ (P j).val b} := by
      ext b v
      simp
    rw [he]
    exact B.conj (P i).property ih

theorem meet_le (A : Set (Atom B)) (b c : Bool) :
    S.G.r (atSide B b A) ≤ S.G.r (atSide B c A) := by
  refine S.infBound (fun P : A => P.val.val c) (fun P => B.unary P.val.property c) _ ?_
  intro s
  have h := atom_test B (fun P : A => P.val) s
  exact (mono S (at_unary B b A) (B.unary h b) (fun _ hv i _ => hv i)).trans_eq
    (B.rank h b c)

theorem meet_rank (A : Set (Atom B)) (b c : Bool) :
    S.G.r (atSide B b A) = S.G.r (atSide B c A) :=
  le_antisymm (meet_le B A b c) (meet_le B A c b)

lemma union_side (b : Bool) (A D : Set (Atom B)) :
    atSide B b (A ∪ D) = atSide B b A ∩ atSide B b D := by
  ext v
  simp only [atSide, mem_setOf_eq, mem_inter_iff, Subtype.forall, mem_union]
  grind

theorem ordered (A D : Set (Atom B)) (b c : Bool) :
    atSide B b A ⊆ atSide B b D ↔ atSide B c A ⊆ atSide B c D := by
  have iffRank (i : Bool) :
      atSide B i A ⊆ atSide B i D ↔ S.G.r (atSide B i (A ∪ D)) = S.G.r (atSide B i A) := by
    rw [union_side]
    constructor
    · intro h
      rw [inter_eq_self_of_subset_left h]
    intro h
    have ha := at_unary B i A
    have he : atSide B i A ∩ atSide B i D = atSide B i A := by
      by_contra ne
      exact (S.G.strict (S.G.meet ha (at_unary B i D)) ha inter_subset_left ne).ne h
    exact fun v hv => (show v ∈ atSide B i A ∩ atSide B i D from he.symm ▸ hv).2
  rw [iffRank, iffRank, meet_rank B (A ∪ D) b c, meet_rank B A b c]

lemma meet_side (b : Bool) (A : Set (Set (Atom B))) (v : V) :
    v ∈ atSide B b (⋃₀ A) ↔ ∀ L ∈ A, v ∈ atSide B b L := by
  simp only [atSide, mem_setOf_eq, Subtype.forall, mem_sUnion]
  grind

def named (P : Bool → Set V) : Set (Atom B) := {a | a.val = P}

lemma named_side {P : Bool → Set V} (hp : B.test P) (b : Bool) :
    atSide B b (named B P) = P b := by
  ext v
  constructor
  · intro h
    exact h ⟨⟨P,hp⟩,rfl⟩
  intro h a
  rw [show a.val.val = P from a.property]
  exact h

theorem compact (b : Bool) : CosetCompact (atSide B b) := by
  intro A _ F ne cos dir
  apply S.compact F ne _ dir
  intro i
  obtain ⟨L,h⟩ := cos i
  exact ⟨⟨atSide B b L, at_unary B b L⟩,h⟩

#print axioms meet_rank
#print axioms ordered
#print axioms compact

end Graviterra.ScalarMeets
end

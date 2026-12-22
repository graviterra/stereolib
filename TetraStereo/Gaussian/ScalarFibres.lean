import TetraStereo.Gaussian.ScalarWitness

/-!
# Graviterra — transfer of cosets and the cost of violating a negative test

The language only needs conjunction, renaming coordinates, existential
projection and the order and meets of unary directions. Two interpretations
may have different ranks. No bound on the number of tests occurs.
-/

noncomputable section
namespace Graviterra.ScalarFibres

open Set Function Cardinal Graviterra.ScalarWitness
open scoped Cardinal

variable {κ : Cardinal.{0}} {I J S X Y : Type}

/-- A common language for the two representations. -/
structure Language where
  Pred : Type → Type
  Unary : Type
  order : Unary → Unary → Prop
  infs : Set Unary → Unary
  direction : ∀ {I : Type}, Pred (Option I) → Unary
  full : ∀ {I : Type}, Pred I
  both : ∀ {I : Type}, Pred I → Pred I → Pred I
  pull : ∀ {I J : Type}, (I → J) → Pred I → Pred J
  drop : ∀ {I : Type}, Pred (Option I) → Pred I

/-- Compactness for a downward directed family of nonempty cosets.
The requirement on directions spells out what is meant by a coset. -/
def CosetCompact {V : Type} [AddCommGroup V] {U : Type} (sub : U → Set V) : Prop :=
  ∀ {A : Type} [Nonempty A] (F : A → Set V), (∀ i, (F i).Nonempty) →
    (∀ i, ∃ L, ∀ a ∈ F i, ∀ b, b ∈ F i ↔ b - a ∈ sub L) →
    (∀ i j, ∃ k, F k ⊆ F i ∩ F j) → ∃ v, ∀ i, v ∈ F i

structure Model (D : Language) (V : Type) [AddCommGroup V] (κ : Cardinal.{0}) where
  G : Geometry V κ
  sub : D.Unary → Set V
  ev : ∀ {I : Type}, D.Pred I → Set (I → V)
  ordered : ∀ L K, D.order L K ↔ sub L ⊆ sub K
  meets : ∀ A v, v ∈ sub (D.infs A) ↔ ∀ L ∈ A, v ∈ sub L
  unary : ∀ L, G.unary (sub L)
  label : ∀ {I : Type} [Fintype I] (P : D.Pred I), G.label (ev P)
  zero : ∀ {I : Type} [Fintype I] (P : D.Pred I), 0 ∈ ev P
  add : ∀ {I : Type} [Fintype I] (P : D.Pred I) {u v}, u ∈ ev P → v ∈ ev P → u + v ∈ ev P
  diff : ∀ {I : Type} [Fintype I] (P : D.Pred I) {u v}, u ∈ ev P → v ∈ ev P → u - v ∈ ev P
  direction : ∀ {I : Type} [Fintype I] (P : D.Pred (Option I)), sub (D.direction P) = vert (ev P)
  full : ∀ {I : Type} [Fintype I], ev (D.full (I := I)) = Set.univ
  both : ∀ {I : Type} [Fintype I] (P Q : D.Pred I), ev (D.both P Q) = ev P ∩ ev Q
  pull : ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → J) (P : D.Pred I) (u : J → V),
    u ∈ ev (D.pull f P) ↔ u ∘ f ∈ ev P
  drop : ∀ {I : Type} [Fintype I] (P : D.Pred (Option I)) (u : I → V),
    u ∈ ev (D.drop P) ↔ ∃ v, plug u v ∈ ev P
  compact : CosetCompact sub

variable {D : Language} [AddCommGroup X] [AddCommGroup Y]

/-- A constraint mentions finitely many arbitrary old symbols and one new vector. -/
structure Constraint (D : Language) (S : Type) where
  t : Finset S
  P : D.Pred (Option ↥t)

variable (M : Model D X κ) (N : Model D Y κ) (x : S → X) (y : S → Y)

def Same : Prop := ∀ (t : Finset S) (P : D.Pred ↥t),
  (fun i : t => x i) ∈ M.ev P ↔ (fun i : t => y i) ∈ N.ev P

theorem Same.symm (h : Same M N x y) : Same N M y x :=
  fun t P => (h t P).symm

def fibre (c : Constraint D S) : Set X :=
  {v | plug (fun i : c.t => x i) v ∈ M.ev c.P}

theorem fibre_coset (c : Constraint D S) (a : X) (ha : a ∈ fibre M x c) (b : X) :
    b ∈ fibre M x c ↔ b - a ∈ M.sub (D.direction c.P) := by
  rw [M.direction]
  let u := fun i : c.t => x i
  change plug u b ∈ M.ev c.P ↔ plug 0 (b - a) ∈ M.ev c.P
  have h : plug 0 (b - a) = plug u b - plug u a := by
    funext i
    cases i <;> simp [plug]
  rw [h]
  change plug u a ∈ M.ev c.P at ha
  constructor
  · exact fun hb => M.diff _ hb ha
  · intro hb
    simpa only [sub_add_cancel] using M.add c.P hb ha

namespace Constraint

def wide : Constraint D S := ⟨∅, D.full⟩

def enlarge {t : Finset S} (c : Constraint D S) (h : c.t ⊆ t) : D.Pred (Option ↥t) :=
  D.pull (Option.map fun i : c.t => (⟨i.val, h i.property⟩ : t)) c.P

theorem enlarge_iff {t : Finset S} (c : Constraint D S) (h : c.t ⊆ t) (v : X) :
    plug (fun i : t => x i) v ∈ M.ev (c.enlarge h) ↔ v ∈ fibre M x c := by
  unfold enlarge
  rw [M.pull]
  have he : plug (fun i : t => x i) v ∘
      Option.map (fun i : c.t => (⟨i.val, h i.property⟩ : t)) = plug (fun i : c.t => x i) v := by
    funext i
    cases i <;> rfl
  rw [he]
  rfl

open scoped Classical in
def conj (c e : Constraint D S) : Constraint D S :=
  ⟨c.t ∪ e.t, D.both (c.enlarge Finset.subset_union_left) (e.enlarge Finset.subset_union_right)⟩

theorem conj_iff (c e : Constraint D S) (v : X) :
    v ∈ fibre M x (c.conj e) ↔ v ∈ fibre M x c ∧ v ∈ fibre M x e := by
  unfold fibre conj
  simp only [mem_setOf_eq, M.both, mem_inter_iff]
  exact and_congr (enlarge_iff M x _ _ _) (enlarge_iff M x _ _ _)

end Constraint

variable {M N x y}

theorem positives (h : Same M N x y) (a : X) :
    ∃ b, ∀ c, a ∈ fibre M x c → b ∈ fibre N y c := by
  let R := {c : Constraint D S // a ∈ fibre M x c}
  have hw : a ∈ fibre M x Constraint.wide := by simp [fibre, Constraint.wide, M.full]
  letI : Nonempty R := ⟨⟨Constraint.wide, hw⟩⟩
  have feas (i : R) : (fibre N y i.val).Nonempty :=
    (N.drop i.val.P _).mp ((h _ (D.drop i.val.P)).mp ((M.drop i.val.P _).mpr ⟨a,i.property⟩))
  have cos (i : R) : ∃ L, ∀ b ∈ fibre N y i.val, ∀ v, v ∈ fibre N y i.val ↔ v - b ∈ N.sub L :=
    ⟨D.direction i.val.P, fibre_coset N y i.val⟩
  have directed (i j : R) : ∃ k : R, fibre N y k.val ⊆ fibre N y i.val ∩ fibre N y j.val :=
    ⟨⟨i.val.conj j.val, (Constraint.conj_iff M x _ _ _).mpr ⟨i.property,j.property⟩⟩,
      fun _ hv => (Constraint.conj_iff N y _ _ _).mp hv⟩
  obtain ⟨b,hb⟩ := N.compact (fun i : R => fibre N y i.val) feas cos directed
  exact ⟨b,fun c hc => hb ⟨c,hc⟩⟩

def directions (M : Model D X κ) (x : S → X) (a : X) : D.Unary :=
  D.infs {L | ∃ c, a ∈ fibre M x c ∧ L = D.direction c.P}

theorem preserves {a : X} {b : Y} (hb : ∀ c, a ∈ fibre M x c → b ∈ fibre N y c)
    {t : Y} (ht : t ∈ N.sub (directions M x a)) :
    ∀ c, a ∈ fibre M x c → b + t ∈ fibre N y c := by
  intro c hc
  apply (fibre_coset N y c b (hb c hc) _).mpr
  rw [add_sub_cancel_left]
  exact (N.meets _ t).mp ht _ ⟨c,hc,rfl⟩

/-- If a new membership appears, find a reverse witness with that
membership and all the former positive memberships. Its difference
with the true source vector witnesses a strict loss of direction. -/
theorem deficit (h : Same M N x y) {a : X} {b : Y}
    (hb : ∀ c, a ∈ fibre M x c → b ∈ fibre N y c)
    (c : Constraint D S) (hn : a ∉ fibre M x c) (hy : b ∈ fibre N y c) :
    ¬ N.sub (directions M x a) ⊆ vert (N.ev c.P) := by
  intro hle
  rw [← N.direction, ← N.ordered] at hle
  obtain ⟨w, hw⟩ := positives (Same.symm M N x y h) b
  have ha : a - w ∈ M.sub (directions M x a) := by
    apply (M.meets _ _).mpr
    rintro _ ⟨e,he,rfl⟩
    exact (fibre_coset M x e w (hw e (hb e he)) a).mp he
  exact hn ((fibre_coset M x c w (hw c hy) a).mpr ((M.ordered _ _).mp hle ha))

/-- Produce a family covering a prescribed source vector, with a bounded
nonnegative charge on each finite parameter list. -/
theorem propose (h : Same M N x y) (a : X) :
    ∃ (p : κ.ord.ToType → Y) (d : List S → κ.ord.ToType → ℝ),
      (∀ l, 0 ≤ d l) ∧
      (∀ l, ∀ F : Finset κ.ord.ToType, ∑ i ∈ F, d l i ≤ (l.length : ℝ) + 1) ∧
      ∀ i, (∀ l, d l i = 0) → ∀ c, (a ∈ fibre M x c ↔ p i ∈ fibre N y c) := by
  classical
  obtain ⟨b,hb⟩ := positives h a
  let K := N.sub (directions M x a)
  have hK : N.G.unary K := N.unary _
  obtain ⟨v, hv, ht⟩ := N.G.rich hK
  have hr : Reads N.G K v := ⟨hv, ht⟩
  let p := fun i => b + v i
  have good (i) (c) : a ∈ fibre M x c → p i ∈ fibre N y c := preserves hb (hv i) c
  let pass (t : Finset S) (i : κ.ord.ToType) :=
    ∀ P : D.Pred (Option ↥t), p i ∈ fibre N y ⟨t,P⟩ → a ∈ fibre M x ⟨t,P⟩
  have charges (t : Finset S) :
      ∃ d : κ.ord.ToType → ℝ, (0 ≤ d) ∧ (∀ i, d i = 0 → pass t i) ∧
        ∀ F : Finset κ.ord.ToType, ∑ i ∈ F, d i ≤ (Fintype.card ↥t : ℝ) + 1 := by
    apply charge N.G hK hr (fun j : t => y j) b (pass t)
    intro i hi
    unfold pass at hi
    push Not at hi
    obtain ⟨P,hy,hn⟩ := hi
    exact ⟨N.ev P, N.label P, hy, deficit h (good i) ⟨t,P⟩ hn hy⟩
  choose d hd hpass hsum using charges
  refine ⟨p,fun l => d l.toFinset,fun l => hd _,?_,?_⟩
  · intro l F
    apply (hsum l.toFinset F).trans
    apply add_le_add_left
    rw [Fintype.card_coe]
    exact Nat.cast_le.mpr (List.toFinset_card_le l)
  · intro i hi c
    have hz : d c.t i = 0 := by simpa using hi c.t.toList
    exact ⟨good i c,hpass c.t i hz c.P⟩

#print axioms deficit
#print axioms propose
#print axioms fibre_coset
#print axioms positives

end Graviterra.ScalarFibres

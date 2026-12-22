import TetraStereo.Gaussian.CentralPartitionSlopes

/-!
# Graviterra — scalar directions on invariant unary domains

It suffices to test a nonzero part of an invariant binary relation
one unary domain at a time. The domain can be restricted to any ambient
language containing the old labels and the one marked graph. The
witness need only be one vector in that domain. The degree of the tested
column does not enter this hypothesis.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
variable {V E J : Type} [AddCommGroup V] [Field E] {D L : Old V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {R : V → V → Prop}
  {T : V →+ V}

def slopes (R : V → V → Prop) (T : V →+ V) := {x | R x (T x)}

def Covers (D L : Old V) (f : E →+* AddMonoid.End V) (B : Subfield E) :=
  ∀ R : V → V → Prop, Binary D R → Stable D R →
    ∀ A : Set V, Unary L A → Fixed D A → A ⊆ Domain R →
      (¬ A ⊆ Vertical R) → ∃ b : B, ¬ A ∩ slopes R (f b.val) ⊆ Vertical R

theorem Directions.covers (h : Directions D f B) : Covers D L f B := by
  intro R r t A _ u d ne
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp ne
  obtain ⟨U,a,n,b,e⟩ := h R r t x (d hx) nx
  exact ⟨b,fun le => n (le ⟨u U a _ hx,e⟩)⟩

theorem Binary.slopes (r : Binary D R) (t : D.has (ScalarTerms.graph T)) :
    Unary D (CentralPartition.slopes R T) := by
  let i : Bool → Option Unit := fun b => if b then none else some ()
  have a := D.drop (D.pull i (D.cap r t))
  unfold Unary
  convert a using 1
  ext v
  change R (v ()) (T (v ())) ↔ ∃ y, R (v ()) y ∧ T (v ()) = y
  simp

theorem Stable.slopes (h : Stable D R) (t : Central D T) :
    Fixed D (CentralPartition.slopes R T) := by
  intro U u x hx
  change R (U x) (T (U x))
  rw [t.comm U u]
  exact h U u _ _ hx

def Extends (L D : Old V) :=
  ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P → L.has P

variable (inc : Extends L D) (named : ∀ b : B, Central D (f b.val))
include inc named

theorem Covers.joint (h : Covers D L f B)
    (R : J → V → V → Prop) (old : ∀ j, Binary D (R j)) (inv : ∀ j, Stable D (R j))
    {W : Set V} (same : ∀ j, Vertical (R j) = W)
    {A : Set V} (u : Unary L A) (a : Fixed D A)
    (d : ∀ j, A ⊆ Domain (R j)) (ne : ¬ A ⊆ W) (s : Finset J) :
    ∃ x ∈ A, x ∉ W ∧ ∀ j ∈ s, ∃ b : B, R j x (f b.val x) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨x,hx,nx⟩ := Set.not_subset.mp ne
    exact ⟨x,hx,nx,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨b,k⟩ := h _ (old j) (inv j) A u a (d j) (by rwa [same j])
    rw [same j] at k
    have v : Unary L (slopes (R j) (f b.val)) := inc ((old j).slopes (named b).old)
    have m : Fixed D (A ∩ slopes (R j) (f b.val)) :=
      fun T t x hx => ⟨a T t x hx.1,(inv j).slopes (named b) T t x hx.2⟩
    obtain ⟨x,hx,nx,e⟩ := ih (A := A ∩ slopes (R j) (f b.val)) (u.cap v) m
      (fun i _ hz => d i hz.1) k
    refine ⟨x,hx.1,nx,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨b,hx.2⟩
    exact e _ hi

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Directions.covers
#print axioms Graviterra.CentralPartition.Binary.slopes
#print axioms Graviterra.CentralPartition.Covers.joint

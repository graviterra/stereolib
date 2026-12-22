import TetraStereo.Gaussian.CentralPartitionSplit

/-!
# Graviterra — testing the center on each nonzero old invariant label

The scalar condition only asks for one nonzero agreement vector, for
each central operator and each nonzero invariant unary label. Literal
intersections and splitting turn it into simultaneous exact scalar
identities on a central projection that does not kill a specified vector.
No measure on a space of factors enters the construction.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
variable {V E J : Type} [AddCommGroup V] [Field E] {D : Old V} {T U : V →+ V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {x : V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

def LocalScalars (D : Old V) (f : E →+* AddMonoid.End V) (B : Subfield E) :=
  ∀ T : V →+ V, Central D T → ∀ A : Set V, Unary D A → Fixed D A →
    (∃ x ∈ A, x ≠ 0) → ∃ b : B, ∃ y ∈ A, y ≠ 0 ∧ T y = f b.val y

def Mask (D : Old V) (T : V →+ V) := Central D T ∧ ∀ x, T (T x) = T x

theorem Mask.id (D : Old V) : Mask D (AddMonoidHom.id V) :=
  ⟨⟨D.diag, fun _ _ _ => rfl⟩,fun _ => rfl⟩

theorem Central.comp (h : Central D T) (k : Central D U) :
    Central D (T.comp U) := by
  refine ⟨old_comp h.old k.old,?_⟩
  intro A ha x
  change T (U (A x)) = A (T (U x))
  rw [k.comm A ha x,h.comm A ha]

theorem Mask.comp (h : Mask D T) (k : Mask D U) : Mask D (T.comp U) := by
  refine ⟨h.1.comp k.1,?_⟩
  intro x
  change T (U (T (U x))) = T (U x)
  rw [k.1.comm T h.1.old,k.2,h.2]

theorem Central.equal (h : Central D T) (k : Central D U) :
    Fixed D {x | T x = U x} := by
  intro A ha x e
  change T (A x) = U (A x)
  rw [h.comm _ ha,k.comm _ ha,show T x = U x from e]

variable (split : Events D) (meets : Meets D)
  (named : ∀ b : B, Central D (f b.val))
include split meets named

theorem LocalScalars.fragment (h : LocalScalars D f B) (t : Central D T) (nx : x ≠ 0) :
    ∃ p : V →+ V, Mask D p ∧ p x ≠ 0 ∧ ∃ b : B, ∀ y, T (p y) = f b.val (p y) := by
  let J := {A : Set V // Unary D A ∧ Fixed D A ∧ x ∈ A}
  let K := {v : V | ∀ A : J, v ∈ A.val}
  have old : Unary D K := meets (fun A : J => A.val) (fun A => A.property.1)
  have inv : Fixed D K := fun U hu v hv A => A.property.2.1 U hu v (hv A)
  obtain ⟨b,y,hy,ny,eq⟩ := h T t K old inv ⟨x,fun A => A.property.2.2,nx⟩
  obtain ⟨p,a,c⟩ := split _ (old_equal t.old (named b).old) (t.equal (named b))
  refine ⟨p,⟨c,a.idem⟩,?_,b,fun z => a.into z⟩
  intro e
  have hz : p y = 0 := hy ⟨_,old_ker a.old,c.ker,e⟩
  exact ny ((a.fixes y eq).symm.trans hz)

theorem LocalScalars.joint_on (h : LocalScalars D f B) (M : J → V →+ V)
    (central : ∀ j, Central D (M j)) (nx : x ≠ 0) (s : Finset J) :
    ∃ p : V →+ V, Mask D p ∧ p x ≠ 0 ∧
      ∀ j ∈ s, ∃ b : B, ∀ y, M j (p y) = f b.val (p y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Mask.id D,nx,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨p,hp,np,e⟩ := ih
    obtain ⟨q,hq,nq,b,k⟩ := h.fragment split meets named (central j) np
    refine ⟨_,hq.comp hp,nq,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨b,fun y => k (p y)⟩
    obtain ⟨c,hc⟩ := e i hi
    refine ⟨c,fun y => ?_⟩
    change M i (q (p y)) = f c.val (q (p y))
    rw [hq.1.comm p hp.1.old y,hc]

theorem LocalScalars.joint [Fintype J] (h : LocalScalars D f B) (M : J → V →+ V)
    (central : ∀ j, Central D (M j)) (nx : x ≠ 0) :
    ∃ p : V →+ V, Mask D p ∧ p x ≠ 0 ∧
      ∀ j, ∃ b : B, ∀ y, M j (p y) = f b.val (p y) := by
  obtain ⟨p,hp,n,e⟩ := h.joint_on split meets named M central nx Finset.univ
  exact ⟨p,hp,n,fun j => e j (Finset.mem_univ j)⟩

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Mask.comp
#print axioms Graviterra.CentralPartition.LocalScalars.fragment
#print axioms Graviterra.CentralPartition.LocalScalars.joint

import TetraStereo.Gaussian.CentralPartitionLocal
import Mathlib.SetTheory.Cardinal.Order

/-!
# Graviterra — making arbitrary central projections disjoint

Well-order an arbitrary family of masks. Replace each image by the
part killed by every earlier mask. The new projections are mutually
orthogonal and their common kernel is unchanged. Only unary intersections
and the splitting of invariant old labels are used.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
variable {V J : Type} [AddCommGroup V] {D : Old V} {p e : J → V →+ V}

def jointKernel (p : J → V →+ V) : Set V := {x | ∀ j, p j x = 0}

theorem joint_unary (meets : Meets D) (m : ∀ j, Mask D (p j)) :
    Unary D (jointKernel p) :=
  meets (fun j => {x | p j x = 0}) (fun j => old_ker (m j).1.old)

theorem joint_fixed (m : ∀ j, Mask D (p j)) : Fixed D (jointKernel p) :=
  fun U u x hx j => (m j).1.ker U u x (hx j)

structure Refinement (D : Old V) (p e : J → V →+ V) : Prop where
  mask : ∀ j, Mask D (e j)
  sub : ∀ j x, p j (e j x) = e j x
  orth : ∀ i j, i ≠ j → ∀ x, e i (e j x) = 0
  common : jointKernel e = jointKernel p

theorem disjoint_refinement (split : Events D) (meets : Meets D)
    (m : ∀ j, Mask D (p j)) : ∃ e, Refinement D p e := by
  obtain ⟨ord,wf⟩ := exists_wellOrder J
  letI := ord
  letI := wf
  let earlier := fun j : J => fun i : {i // i < j} => p i.val
  let A := fun j => {x | p j x = x} ∩ jointKernel (earlier j)
  have old (j : J) : Unary D (A j) :=
    (old_equal (m j).1.old (Mask.id D).1.old).cap
      (joint_unary meets (p := earlier j) (fun i => m i.val))
  have inv (j : J) : Fixed D (A j) :=
    ((m j).1.equal (Mask.id D).1).cap (joint_fixed (p := earlier j) (fun i => m i.val))
  choose e r c using fun j => split _ (old j) (inv j)
  have left {i j : J} (h : i < j) (x : V) : e i (e j x) = 0 := by
    have z : p i (e j x) = 0 := ((r j).into x).2 ⟨i,h⟩
    exact ((show p i (e i (e j x)) = e i (e j x) from ((r i).into _).1).symm.trans
      (((m i).1.comm _ (c i).old _).trans ((congrArg (e i) z).trans (e i).map_zero)))
  refine ⟨e,fun j => ⟨c j,(r j).idem⟩,fun j x => ((r j).into x).1,?_,?_⟩
  · intro i j ne x
    rcases ne.lt_or_gt with h|h
    · exact left h x
    exact ((c i).comm _ (c j).old _).trans (left h x)
  ext x
  constructor
  · intro h j
    apply wellFounded_lt.induction j
    intro i ih
    have a : p i x ∈ A i := by
      refine ⟨(m i).2 _,?_⟩
      intro k
      exact ((m k.val).1.comm _ (m i).1.old _).trans
        ((congrArg (p i) (ih _ k.property)).trans (p i).map_zero)
    exact ((r i).fixes _ a).symm.trans (((c i).comm _ (m i).1.old _).trans
      ((congrArg (p i) (h i)).trans (p i).map_zero))
  intro h j
  exact (show p j (e j x) = e j x from ((r j).into x).1).symm.trans
    (((m j).1.comm _ (c j).old _).trans ((congrArg (e j) (h j)).trans (e j).map_zero))

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.joint_unary
#print axioms Graviterra.CentralPartition.disjoint_refinement

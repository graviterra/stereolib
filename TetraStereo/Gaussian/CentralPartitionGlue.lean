import TetraStereo.Gaussian.CentralPartitionRefine
import TetraStereo.Gaussian.CentralPartitionAgreement

/-!
# Graviterra — gluing an arbitrary orthogonal family of old central maps

Finite sums solve every finite subsystem of the target equations.
Coset compactness realizes the entire system, with the output zero on
the remaining summand. Literal binary meets make the resulting graph
old. There is no choice of pointwise representatives at a measure space.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
variable {V J : Type} [AddCommGroup V] {D : Old V} {e T : J → V →+ V}
  {K M N : V →+ V} {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

def BinaryMeets (D : Old V) := ∀ {I : Type} (R : I → V → V → Prop),
  (∀ i, Binary D (R i)) → Binary D (fun x y => ∀ i, R i x y)

theorem equal_outputs (m : D.has (ScalarTerms.graph M)) (n : D.has (ScalarTerms.graph N)) :
    Binary D (fun x y => M x = N y) := by
  let f := fun i b : Bool => if b then none else some i
  have h := D.drop (D.cap (D.pull (f false) m) (D.pull (f true) n))
  unfold Binary
  convert h using 1
  ext v
  change M (v false) = N (v true) ↔ ∃ a, M (v false) = a ∧ N (v true) = a
  simp [eq_comm]

variable (hd : InAmbient H D) (meets : Meets D) (m : ∀ j, Mask D (e j))
  (orth : ∀ i j, i ≠ j → ∀ x, e i (e j x) = 0)
  (k : Retract D (jointKernel e) K) (c : Central D K)
  (t : ∀ j, Central D (T j))
include hd meets m orth k c t

theorem simultaneous (x : V) :
    ∃! y : V, K y = 0 ∧ ∀ j, e j y = T j (e j x) := by
  classical
  let F (s : Finset J) := {y | K y = 0 ∧ ∀ j ∈ s, e j y = T j (e j x)}
  have ne (s : Finset J) : (F s).Nonempty := by
    refine ⟨∑ i ∈ s, T i (e i x),?_,?_⟩
    · rw [map_sum]
      refine Finset.sum_eq_zero ?_
      intro i _
      rw [c.comm _ (t i).old,c.comm _ (m i).1.old,k.into x i,(T i).map_zero]
    intro j hj
    rw [map_sum,Finset.sum_eq_single_of_mem j hj]
    · rw [(m j).1.comm _ (t j).old,(m j).2]
    intro i _ ni
    rw [(m j).1.comm _ (t i).old,orth j i ni.symm,(T i).map_zero]
  have cos (s : Finset J) : ∃ L : {A : Set V // S.G.unary A},
      ∀ a ∈ F s, ∀ b, b ∈ F s ↔ b-a ∈ L.val := by
    have h := (old_ker k.old).cap
      (joint_unary meets (p := fun i : s => e i.val) (fun i => m i.val))
    refine ⟨⟨_,h.label hd⟩,?_⟩
    intro a ha b
    constructor
    · intro hb
      constructor
      · change K (b-a) = 0
        rw [map_sub,hb.1,ha.1,sub_self]
      intro i
      exact (map_sub (e i.val) b a).trans (sub_eq_zero.mpr
        ((hb.2 _ i.property).trans (ha.2 _ i.property).symm))
    intro hb
    refine ⟨(sub_eq_zero.mp ((map_sub K b a).symm.trans hb.1)).trans ha.1,?_⟩
    intro i hi
    exact (sub_eq_zero.mp ((map_sub (e i) b a).symm.trans (hb.2 ⟨i,hi⟩))).trans (ha.2 i hi)
  have dir (s u : Finset J) : ∃ w, F w ⊆ F s ∩ F u :=
    ⟨s ∪ u,fun _ h => ⟨⟨h.1,fun _ hi => h.2 _ (Finset.mem_union_left _ hi)⟩,
      h.1,fun _ hi => h.2 _ (Finset.mem_union_right _ hi)⟩⟩
  obtain ⟨y,hy⟩ := S.compact F ne cos dir
  have all (j : J) := (hy {j}).2 j (Finset.mem_singleton_self j)
  refine ⟨y,⟨(hy ∅).1,all⟩,?_⟩
  rintro z ⟨hz,h⟩
  have j : z-y ∈ jointKernel e :=
    fun i => (map_sub (e i) z y).trans (sub_eq_zero.mpr ((h i).trans (all i).symm))
  apply sub_eq_zero.mp
  rw [← k.fixes _ j,map_sub,hz,(hy ∅).1,sub_self]

theorem glue (bm : BinaryMeets D) :
    ∃ U : V →+ V, Central D U ∧ ∀ x, K (U x) = 0 ∧ ∀ j, e j (U x) = T j (e j x) := by
  have o : Binary D (fun x y => K y = 0 ∧ ∀ j, e j y = T j (e j x)) :=
    D.cap (D.pull (fun _ : Unit => true) (old_ker k.old))
      (bm (fun j x y => e j y = T j (e j x)) (fun j =>
        D.pull Bool.not (equal_outputs (m j).1.old (old_comp (t j).old (m j).1.old))))
  obtain ⟨U,u,a⟩ := o.choose hd (simultaneous hd meets m orth k c t)
  have b (x : V) := (a x _).mp rfl
  refine ⟨U,⟨u,?_⟩,b⟩
  intro Y hy x
  apply (a _ _).mpr
  constructor
  · rw [c.comm _ hy,(b x).1,Y.map_zero]
  intro j
  rw [(m j).1.comm _ hy,(b x).2,(m j).1.comm _ hy,(t j).comm _ hy]

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.equal_outputs
#print axioms Graviterra.CentralPartition.simultaneous
#print axioms Graviterra.CentralPartition.glue

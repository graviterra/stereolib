import TetraStereo.Gaussian.CentralPartitionGood
import TetraStereo.Gaussian.CentralPartitionRank

/-!
# Graviterra — stability of one-column rank under a central defect

On the good summand, all entries of the column pay their full rank.
On the bad summand, the input alone still pays one copy. An independent
column of length m therefore has excess bounded by (m−1) times the largest
missing scalar mass. The bad subspace controlling all columns is the same.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable
variable {V E I : Type} [AddCommGroup V] [Field E] {D : Old V} {K U : V →+ V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {A : Set V}
  {q : B → V →+ V} {a : I → E} {P Q : Set (I → V)} {i : I}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  [Fintype I] (r : Ranks H)

def Linked (f : E →+* AddMonoid.End V) (a : I → E) (i : I) (Q : Set (I → V)) :=
  ∀ v ∈ Q, ∀ j, f (a j) (v i) = v j

include r in
theorem Linked.read (h : Linked f a i Q) (old : H.alg.has Q) :
    S.G.d Q = S.G.d (select (fun _ : Unit => i) '' Q) := by
  apply select_rank r old
  intro v hv z
  funext j
  exact (h v hv j).symm.trans ((congrArg (f (a j)) (congrFun z ())).trans (f _).map_zero)

variable (hd : InAmbient H D)
include r hd

theorem Best.kernel (h : Best D f B A K U q) (old : H.alg.has Q) (link : Linked f a i Q) :
    S.G.d (part (act K I) Q) ≤ S.G.r (residual q) := by
  have w := part_has (act_has (J := I) (hd h.good.old)) old
  have l : Linked f a i (part (act K I) Q) := fun v hv => link v hv.1
  have k := old_ker (hd h.good.old)
  rw [l.read r w,h.bad,← node_rank r k]
  apply mono r (image_has (select_has H.alg _) w) k
  rintro _ ⟨v,hv,rfl⟩
  exact congrFun hv.2 i

variable [Module ℚ V] (split : Events D) (named : ∀ b : B, Central D (f b.val))
  (comm : ∀ i, ∀ T : V →+ V, D.has (ScalarTerms.graph T) → Function.Commute T (f (a i)))
  (ind : LinearIndependent B a) (lin : WithLinear D ℚ)
  (keep : ∀ i, ∀ y ∈ P, f (a i) ∘ y ∈ P) (hp : D.has P) (inv : ColumnInvariant.Invariant D P)
  (old : H.alg.has Q) (sub : Q ⊆ P) (link : Linked f a i Q)
include split named comm ind lin keep hp inv old sub link

theorem Best.image (h : Best D f B A K U q) :
    (Fintype.card I : ℝ) * S.G.d (act K I '' Q) ≤ S.G.d (act K I '' P) := by
  have k := act_has (J := I) (hd h.good.old)
  have l : Linked f a i (act K I '' Q) := by
    rintro _ ⟨v,hv,rfl⟩ j
    exact (comm j K h.good.old (v i)).symm.trans (congrArg K (link v hv j))
  rw [l.read r (image_has k old)]
  apply axis_rank r (image_has (select_has H.alg _) (image_has k old)) (image_has k (hd hp))
  rintro j _ ⟨v,hv,rfl⟩
  have u : v i ∈ A := by
    obtain ⟨w,_,rfl⟩ := hv
    exact h.good.into _
  have s : v ∈ P := by
    obtain ⟨w,hw,rfl⟩ := hv
    exact inv K h.good.old _ (sub hw)
  have x : (fun j => f (a j) (v i)) ∈ P := (funext (l v hv)).symm ▸ s
  refine ⟨_,h.axes split named comm ind lin hd keep hp inv u x j,?_⟩
  change K ∘ ColumnInvariant.axis j (v i) = ColumnInvariant.axis j (v i)
  rw [← ColumnInvariant.axis_map,h.good.fixes _ u]

theorem Best.estimate (h : Best D f B A K U q) :
    (Fintype.card I : ℝ) * S.G.d Q - S.G.d P ≤
      ((Fintype.card I : ℝ)-1) * S.G.r (residual q) := by
  letI : Nonempty I := ⟨i⟩
  have p := h.image r hd split named comm ind lin keep hp inv old sub link
  have a := h.kernel r hd old link
  have n : 0 ≤ (Fintype.card I : ℝ)-1 := sub_nonneg.mpr
    (by exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos))
  have k := act_has (J := I) (hd h.good.old)
  have b : S.G.d (part (act K I) Q) ≤ S.G.d (part (act K I) P) :=
    mono r (part_has k old) (part_has k (hd hp)) (fun _ hv => ⟨sub hv.1,hv.2⟩)
  rw [nullity r k old,nullity r k (hd hp)]
  linarith only [p,b,mul_le_mul_of_nonneg_left a n]

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Best.kernel
#print axioms Graviterra.CentralPartition.Best.image
#print axioms Graviterra.CentralPartition.Best.estimate

import TetraStereo.Gaussian.ColumnCompanionCore
import TetraStereo.Gaussian.ScalarFullRank
import TetraStereo.Gaussian.ShearDyadicRows

/-!
# Graviterra — regular scalar multiplication as an old graph

The rows of the repeated matrix expand the products of basis elements
with the scalar. The resulting graph is old in arity twice the degree.
Its projection onto the input coordinates is an isomorphism.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function ScalarTerms ScalarTable ScalarWitness ColumnInvariant
variable {V I E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {f : E →+* AddMonoid.End V} {e : I → E} [Fintype I]

def matrixGraph (f : E →+* AddMonoid.End V) (M : I → I → E) : Set (I × Bool → V) :=
  {x | ∀ i, (∑ j, f (M i j) (x (j,false))) = x (i,true)}

theorem matrix_old [Module ℚ V] (lin : WithLinear D ℚ)
    (name : ∀ a, D.has (ScalarTerms.graph (f a))) (M : I → I → E) :
    D.has (matrixGraph f M) :=
  D.all _ fun i => D.pull (plug (fun j => (j,false)) (i,true)) (row lin (M i) name)

theorem matrix_rank (T : Ranks H) {M : I → I → E} (hp : H.alg.has (matrixGraph f M)) :
    S.G.d (matrixGraph f M) = (Fintype.card I : ℝ) := by
  let left : I → I × Bool := fun i => (i,false)
  have im : select left '' matrixGraph f M = univ := by
    apply eq_univ_of_forall
    intro x
    let y : I × Bool → V := fun p => if p.2 then ∑ j, f (M p.1 j) (x j) else x p.1
    exact ⟨y,fun _ => rfl,rfl⟩
  rw [select_rank T hp left _,im,T.whole]
  intro x hx hz
  have h (i : I) : x (i,false) = 0 := congrFun hz i
  funext p
  rcases p with ⟨i,_|_⟩
  · exact h i
  change x (i,true) = 0
  rw [← hx i]
  simp [h]

variable {B : Subfield E} {z : E} {M : I → I → B}

def Coordinates (e : I → E) (z : E) (M : I → I → B) : Prop :=
  ∀ i, (∑ j, (M i j).val * e j) = e i * z

theorem Coordinates.sends (coord : Coordinates e z M) (f : E →+* AddMonoid.End V)
    (x : Bool → V) (hx : x ∈ ScalarTerms.graph (f z)) :
    col f e x ∈ matrixGraph (f.comp B.subtype) M := by
  intro i
  have h := congrArg (fun c => f c (x false)) (coord i)
  simp only [map_sum,map_mul] at h
  change (∑ j, f (M i j).val (f (e j) (x false))) = f (e i) (x true)
  rw [← show f z (x false) = x true from hx]
  exact (Shear.OrbitTest.sum_eval (fun j => f (M i j).val * f (e j))
    Finset.univ (x false)).symm.trans h

theorem Context.scalar [Module ℚ V] (C : Context H D f e)
    (name : ∀ b : B, D.has (ScalarTerms.graph (f b.val)))
    (hz : H.alg.has (ScalarTerms.graph (f z))) (coord : Coordinates e z M) :
    Match H D f e (ScalarTerms.graph (f z)) (matrixGraph (f.comp B.subtype) M) := by
  have h := matrix_old (f := f.comp B.subtype) C.linear name M
  exact ⟨hz,h,coord.sends f,by rw [graph_rank C.ranks hz,mul_one,matrix_rank C.ranks (C.inside h)]⟩

#print axioms matrix_old
#print axioms matrix_rank
#print axioms Coordinates.sends
#print axioms Context.scalar

end Graviterra.ColumnCompanion
end

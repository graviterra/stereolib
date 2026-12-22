import TetraStereo.Gaussian.ColumnCompanionBasis
import TetraStereo.Gaussian.ColumnCompanionMap
import Mathlib.Data.Fintype.BigOperators

/-!
# Graviterra — explicit regular substitution for a rectangular matrix

Each scalar entry is replaced by its multiplication block. Kernels and
images on every old domain are matched simultaneously, including empty
matrices. The result uses the actual arithmetic ranks on the two powers.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function Module ScalarTerms ScalarTable ScalarWitness ColumnInvariant
variable {V I J L E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (J → V)} {f : E →+* AddMonoid.End V} [Fintype I] [Fintype J] [Fintype L]
  {B : Subfield E} {K : Subalgebra B E} {b : Basis I B K}

def matrix (f : E →+* AddMonoid.End V) (a : L → J → E) (x : J → V) (l : L) :=
  ∑ j, f (a l j) (x j)

def substituteMatrix (b : Basis I B K) (a : L → J → K) (p : I × L) (q : I × J) :=
  regular b (a p.2 q.2) p.1 q.1

variable [Module ℚ V]

theorem matrix_named (lin : WithLinear D ℚ) (name : ∀ a, D.has (ScalarTerms.graph (f a)))
    (a : L → J → E) : D.has (plot (matrix f a)) := by
  let pos (l : L) : Option J → J ⊕ L := plug Sum.inl (.inr l)
  have h := D.all (fun l : L => {u : J ⊕ L → V |
    (∑ j, f (a l j) (u (.inl j))) = u (.inr l)}) (fun l => D.pull (pos l) (row lin (a l) name))
  convert h using 1
  ext u
  change u ∘ Sum.inr = matrix f a (u ∘ Sum.inl) ↔ _
  rw [eq_comm,funext_iff]
  rfl

variable (C : Context H D f (entries b)) (name : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (arith : ∀ z : E, H.alg.has (ScalarTerms.graph (f z)))

include C name arith

theorem intertwines_matrix (a : L → J → K) :
    Intertwines H D f (entries b) (matrix f (fun l j => (a l j).val))
      (matrix (f.comp B.subtype) (substituteMatrix b a)) := by
  have lin : WithLinear H.alg ℚ := ⟨fun q => C.inside (C.linear.scalar q),C.inside C.linear.sum⟩
  refine ⟨matrix_named lin arith _,matrix_named C.linear name _,fun x => ?_⟩
  funext p
  change (∑ q : I × J, (f.comp B.subtype) (substituteMatrix b a p q)
    (col f (entries b) x q)) = f (entries b p.1) (∑ j, f (a p.2 j).val (x j))
  rw [Fintype.sum_prod_type_right,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let y := ScalarLift.pair (x j) (f (a p.2 j).val (x j))
  exact (coordinates b (a p.2 j)).sends f y rfl p.1

theorem matrix_law (a : L → J → K) (hp : D.has P) :
    let A := matrix f (fun l j => (a l j).val)
    let R := matrix (f.comp B.subtype) (substituteMatrix b a)
    Match H D f (entries b) (A '' P) (R '' copies I P) ∧
      Match H D f (entries b) (part A P) (part R (copies I P)) :=
  (intertwines_matrix C name arith a).exact_ranks C (C.old hp)

#print axioms matrix_named
#print axioms intertwines_matrix
#print axioms matrix_law

end Graviterra.ColumnCompanion
end

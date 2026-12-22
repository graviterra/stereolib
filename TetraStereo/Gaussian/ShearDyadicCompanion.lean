import TetraStereo.Gaussian.ShearDyadicResidual
import TetraStereo.Gaussian.ShearDyadicRows

/-!
# Graviterra — a companion relation with operator coefficients

At any infinite orbit in a ranked arithmetic table, an operator polynomial
with observed or central coefficients and injective leading term is bijective.
No commutation between different coefficients is assumed. More generally
their graphs need only be arithmetic and invariant under the arithmetic
operators preserving the old observations.

The equation on d+1 vectors is the single row ∑ᵢ Aᵢvᵢ = 0. The input is its
first d coordinates, the output its last d. An orbit test forces the only
solution with vᵢ₊₁ = Uvᵢ to be the all-zero tuple.
-/

noncomputable section
namespace Graviterra.Shear.OrbitTest
open Function Set ScalarMeets ScalarTerms ScalarTable

variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E} {U : ℕ → V →+ V}
  {d : ℕ}

structure Coefficient (H : Ambient S) (D : Old V) (A : AddMonoid.End V) : Prop where
  graph : H.alg.has (ScalarTerms.graph A)
  stable : ∀ Z : V →+ V, H.alg.has (ScalarTerms.graph Z) → Preserves D Z →
    ∀ x, A (Z x) = Z (A x)

theorem admissible (inc : InAmbient H D) {A : AddMonoid.End V}
    (h : D.has (ScalarTerms.graph A) ∨ Central H A) : Coefficient H D A := by
  rcases h with h|h
  · exact ⟨inc h, fun _ _ keep x => keep h (ScalarLift.pair x (A x)) rfl⟩
  exact ⟨h.1,fun _ hz _ => h.2 _ hz⟩

variable (A : Fin (d+1) → AddMonoid.End V)

def equations := {v : Fin (d+1) → V | (∑ i, A i (v i)) = 0}

lemma unique (lead : Injective (A (Fin.last d))) :
    part (select (Fin.castSucc : Fin d → Fin (d+1))) (equations A) = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨?_,rfl⟩)
  · intro v hv
    have zero (i : Fin d) : v i.castSucc = 0 := congrFun hv.2 i
    have eq : (∑ i, A i (v i)) = 0 := hv.1
    rw [Fin.sum_univ_castSucc] at eq
    simp only [zero,_root_.map_zero,Finset.sum_const_zero,zero_add] at eq
    exact funext fun i => Fin.lastCases (lead (eq.trans (_root_.map_zero _).symm)) zero i
  change (∑ i, A i 0) = 0
  simp

def polynomial (X : AddMonoid.End V) : AddMonoid.End V := ∑ i, A i * X ^ i.val

theorem arithmetic (T : Ranks H) (h : ∀ i, H.alg.has (ScalarTerms.graph (A i)))
    {X : AddMonoid.End V} (hx : H.alg.has (ScalarTerms.graph X)) :
    H.alg.has (ScalarTerms.graph (polynomial A X)) :=
  graph_sum T (C := fun i => A i * X ^ i.val) (fun i => graph_mul (h i) (graph_pow hx _))

variable (M : Setup H D C q U) (h : ∀ i, Coefficient H D (A i))
  (lead : Injective (A (Fin.last d)))
include M h lead

theorem trivial {x : V} (hx : polynomial A (U 0) x = 0) : x = 0 := by
  have hp : H.alg.has (equations A) := row_kernel M.ranks (fun i => (h i).graph)
  have st : ∀ Z : V →+ V, H.alg.has (ScalarTerms.graph Z) → Preserves D Z →
      ∀ v ∈ equations A, Z ∘ v ∈ equations A := by
    intro Z hz keep v hv
    change (∑ i, A i (Z (v i))) = 0
    change (∑ i, A i (v i)) = 0 at hv
    simp only [fun i => (h i).stable Z hz keep,← map_sum,hv,_root_.map_zero]
  have test := free M hp st Fin.castSucc Fin.succ (unique A lead)
  let X : AddMonoid.End V := U 0
  let v : Fin (d+1) → V := fun i => (X ^ i.val) x
  have inside : v ∈ equations A := by
    unfold polynomial at hx
    rw [sum_eval] at hx
    exact hx
  have shift : residual Fin.castSucc Fin.succ (U 0) v = 0 := by
    rw [res_zero]
    intro j
    change (X ^ (j.val+1)) x = X ((X ^ j.val) x)
    rw [pow_succ']
    rfl
  have e : v = 0 := test.subset ⟨inside,shift⟩
  have b := congrFun e 0
  change (X ^ 0) x = 0 at b
  rwa [pow_zero] at b

theorem invertible : Bijective (polynomial A (U 0)) := by
  have hx : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
  have hp := arithmetic A M.ranks (fun i => (h i).graph) (X := U 0) hx
  have hz : H.alg.has (ScalarTerms.graph (0 : V →+ V)) :=
    H.alg.sub (fun b : Bool => if b then some true else none) H.alg.diag
  have he : ScalarTerms.graph (polynomial A (U 0)) ∩ ScalarTerms.graph (0 : V →+ V) = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨_root_.map_zero _,rfl⟩)
    rintro v ⟨a,b⟩
    have y : v true = 0 := Eq.symm b
    have x := trivial A M h lead ((show polynomial A (U 0) (v false) = v true from a).trans y)
    exact funext fun j => by cases j with | false => exact x | true => exact y
  have bij := (full_gap M.ranks hp (X := 0) hz he).invertible
  simpa only [AddMonoidHom.zero_apply,sub_zero] using bij

#print axioms admissible
#print axioms unique
#print axioms arithmetic
#print axioms trivial
#print axioms invertible

end Graviterra.Shear.OrbitTest
end

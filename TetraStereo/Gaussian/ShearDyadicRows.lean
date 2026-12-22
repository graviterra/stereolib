import TetraStereo.Gaussian.ScalarArithmetic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Graviterra — identifying arithmetic rows of operator coefficients

Finite sums and compositions use only labelled graphs and addition.
No rational module structure or scalar field for the coefficients is needed.
-/

noncomputable section
namespace Graviterra.Shear.OrbitTest
open Set Function ScalarMeets ScalarTerms ScalarTable

variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
    {H : Ambient S} {D : Old V}

theorem graph_mul {X Y : AddMonoid.End V} (hx : D.has (ScalarTerms.graph X))
    (hy : D.has (ScalarTerms.graph Y)) : D.has (ScalarTerms.graph (X * Y)) := by
  have h := D.drop (D.cap (D.pull (fun b : Bool => if b then none else some false) hy)
    (D.pull (fun b : Bool => if b then some true else none) hx))
  convert h using 1
  ext u
  change X (Y (u false)) = u true ↔ ∃ v, Y (u false) = v ∧ X v = u true
  simp

theorem graph_pow {X : AddMonoid.End V} (hx : D.has (ScalarTerms.graph X)) (n : ℕ) :
    D.has (ScalarTerms.graph (X ^ n : AddMonoid.End V)) := by
  induction n with
  | zero => rw [pow_zero]; exact D.diag
  | succ n ih => rw [pow_succ]; exact graph_mul ih hx

lemma sum_eval {W : Type} [AddCommGroup W] (A : J → V →+ W) (s : Finset J) (v : V) :
    (∑ j ∈ s, A j) v = ∑ j ∈ s, A j v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact congrArg (A j v + ·) ih

variable (T : Ranks H) [Fintype I] [Fintype J]

def row (C : J → AddMonoid.End V) (f : J → I) : (I → V) →+ (Unit → V) :=
  ∑ j, (act (C j) Unit).comp (select (fun _ => f j))

omit [Fintype I] in
lemma row_apply (C : J → AddMonoid.End V) (f : J → I) (u : I → V) :
    row C f u () = ∑ j, C j (u (f j)) := by
  simp only [row, sum_eval, Finset.sum_apply]
  rfl

include T in
lemma row_has [Nonempty I] {C : J → AddMonoid.End V} (h : ∀ j, H.alg.has (ScalarTerms.graph (C j)))
    (f : J → I) : H.alg.has (plot (row C f)) := by
  classical
  let l : Unit → I := fun _ => Classical.arbitrary I
  have z : H.alg.has (plot (0 : (I → V) →+ (Unit → V))) := by
    simpa only [sub_self] using minus_has T (select_has H.alg l) (select_has H.alg l)
  unfold row
  induction Finset.univ (α := J) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact z
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    simpa only [zero_sub,sub_neg_eq_add] using
      minus_has T (map_has (h j) (fun _ : Unit => f j)) (minus_has T z ih)

include T in
theorem row_kernel [Nonempty I] {C : I → AddMonoid.End V}
    (h : ∀ i, H.alg.has (ScalarTerms.graph (C i))) :
    H.alg.has {v : I → V | (∑ i, C i (v i)) = 0} := by
  have a := part_has (row_has T h id) H.alg.full
  convert a using 1
  ext u
  change (∑ i, C i (u i)) = 0 ↔ u ∈ univ ∧ row C id u = 0
  constructor
  · intro e
    exact ⟨mem_univ _,funext fun _ => (row_apply C id u).trans e⟩
  exact fun e => (row_apply C id u).symm.trans (congrFun e.2 ())

include T in
theorem graph_sum {C : J → AddMonoid.End V} (h : ∀ j, H.alg.has (ScalarTerms.graph (C j))) :
    H.alg.has (ScalarTerms.graph (∑ j, C j : AddMonoid.End V)) := by
  let f : Unit ⊕ Unit → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have a := H.alg.pull f (row_has T h (fun _ => ()))
  convert a using 1
  ext u
  change (∑ j, C j) (u false) = u true ↔ (fun _ : Unit => u true) =
    row C (fun _ => ()) (fun _ => u false)
  rw [sum_eval]
  have eq := row_apply C (fun _ => ()) (fun _ => u false)
  exact ⟨fun h => funext fun _ => (eq.trans h).symm,
    fun h => eq.symm.trans (congrFun h ()).symm⟩

#print axioms graph_mul
#print axioms graph_pow
#print axioms row_kernel
#print axioms graph_sum

end Graviterra.Shear.OrbitTest
end

import TetraStereo.Gaussian.CentralPartition
import TetraStereo.Gaussian.ScalarLocalTest

/-!
# Graviterra — avoidance rules out every old recurrence on a single vector

A monic recurrence on x makes the first d iterates of x predictable as
a tuple modulo zero. The old maps in the recurrence need not be central.
Repeated exponents are allowed. The degree bound is retained for the
converse, where a failed finite test will supply a short recurrence.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarIteration ScalarTable
variable {V : Type} [AddCommGroup V] {S : Hat.System} [Module ℚ (Space S)]
  {D : Old (Space S)} {X : AddMonoid.End (Space S)}

/-- No single nonzero vector admits a monic recurrence through degree n. -/
def NoRecurrence (D : Old V) (X : AddMonoid.End V) (n : ℕ) :=
  ∀ (d : ℕ), d ≤ n → ∀ {I : Type} (s : Finset I) (k : I → ℕ), (∀ i ∈ s, k i < d) →
    ∀ A : I → V →+ V, (∀ i ∈ s, D.has (ScalarTerms.graph (A i))) →
    ∀ x, (X^d) x + ∑ i ∈ s, A i ((X^(k i)) x) = 0 → x = 0

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ)
include hd cl lin

theorem predictable (a : Avoids D X) (d : ℕ) (x : Space S)
    (det : ∀ T : Module.End ℚ (Space S), EndPreserves D T →
      (∀ i < d, T ((X^i) x) = 0) → T ((X^d) x) = 0) : x = 0 := by
  cases d with
  | zero =>
    have h := det LinearMap.id (fun {_} [_] {_} _ _ hv => hv) (fun _ hi => by omega)
    rw [pow_zero] at h
    exact h
  | succ d =>
    let w : Fin (d+1) → Space S := fun i => (X^i.val) x
    have h : ScalarLocal.Predicts D {0} w X := by
      intro T ht hz
      have low (i : ℕ) (hi : i < d+1) : T ((X^i) x) = 0 :=
        congrFun (show T ∘ w = 0 from hz) ⟨i,hi⟩
      have high := det T ht low
      change T ∘ (X ∘ w) = 0
      funext i
      change T (X ((X^i.val) x)) = 0
      have e : T ((X^(i.val+1)) x) = 0 := by
        by_cases u : i.val+1 = d+1
        · rwa [u]
        exact low _ (by omega)
      rw [pow_succ'] at e
      exact e
    have zero : w ∈ ({0} : Set (Fin (d+1) → Space S)) :=
      ScalarLocal.vanishes hd lin cl (bot_has D) a h
    change w = 0 at zero
    have e : (X^0) x = 0 := congrFun zero 0
    rwa [pow_zero] at e

theorem no_recurrence (a : Avoids D X) (n : ℕ) : NoRecurrence D X n := by
  intro d _ I s k deg A old x e
  apply predictable hd cl lin a d x
  intro T ht low
  have m := congrArg T e
  rw [map_add,map_sum,T.map_zero,Finset.sum_eq_zero,add_zero] at m
  · exact m
  intro i hi
  have c : T (A i ((X^(k i)) x)) = A i (T ((X^(k i)) x)) :=
    (ColumnMinimum.commute (X := T.toAddMonoidHom) ht (old i hi) _).symm
  rw [c,low _ (deg i hi),(A i).map_zero]

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.predictable
#print axioms Graviterra.CentralPartition.no_recurrence

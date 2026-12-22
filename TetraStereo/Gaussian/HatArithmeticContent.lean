import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Graviterra — extracting the content of an operator polynomial

For a chain ring whose nonunits are nilpotent, an operator test for
leading units implies the same test for any unit coefficient. Every
polynomial value factors into a coefficient dividing all the others
times a commuting unit. This works even at the zero polynomial.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Content

variable {R E : Type} [CommRing R] [Ring E] (f : R →+* E) (U : E)

def evaluate {d : ℕ} (a : Fin (d+1) → R) : E :=
  ∑ i, f (a i) * U^i.val

def Leading : Prop :=
  ∀ (d : ℕ) (a : Fin (d+1) → R), IsUnit (a (Fin.last d)) → IsUnit (evaluate f U a)

variable (commutes : ∀ x, Commute (f x) U)
  (nil : ∀ x : R, ¬ IsUnit x → IsNilpotent x) (lead : Leading f U)

include commutes

theorem pair (a b : R) (i j : ℕ) : Commute (f a * U^i) (f b * U^j) := by
  have hab : Commute (f a) (f b) := by
    show f a * f b = f b * f a
    rw [← map_mul,mul_comm,map_mul]
  exact (hab.mul_right ((commutes a).pow_right j)).mul_left
    (((commutes b).symm.pow_left i).mul_right (((Commute.refl U).pow_left i).pow_right j))

theorem scalar {d : ℕ} (a : Fin (d+1) → R) (x : R) :
    Commute (f x) (evaluate f U a) := by
  apply Commute.sum_right
  intro i _
  simpa only [pow_zero,mul_one] using pair f U commutes x (a i) 0 i.val

include nil lead

theorem primitive {d : ℕ} (a : Fin (d+1) → R) (h : ∃ i, IsUnit (a i)) :
    IsUnit (evaluate f U a) := by
  induction d with
  | zero =>
    obtain ⟨i,hi⟩ := h
    have he : i = Fin.last 0 := Fin.ext (by omega)
    exact lead _ a (he ▸ hi)
  | succ d ih =>
    by_cases ht : IsUnit (a (Fin.last (d+1)))
    · exact lead _ a ht
    let b := fun i : Fin (d+1) => a i.castSucc
    have hb : ∃ i, IsUnit (b i) := by
      obtain ⟨i,hi⟩ := h
      induction i using Fin.lastCases with
      | last => exact (ht hi).elim
      | cast j => exact ⟨j,hi⟩
    have hu := ih b hb
    have hn := ((commutes _).pow_right (Fin.last (d+1)).val).isNilpotent_mul_right
      ((nil _ ht).map f)
    unfold evaluate
    rw [Fin.sum_univ_castSucc]
    apply hn.isUnit_add_left_of_commute hu
    exact Commute.sum_right _ _ _ (fun _ _ => pair f U commutes _ _ _ _)

theorem factor {d : ℕ} (a : Fin (d+1) → R) (i : Fin (d+1))
    (ha : ∀ j, a i ∣ a j) :
    ∃ v : E, IsUnit v ∧ Commute (f (a i)) v ∧ evaluate f U a = f (a i) * v := by
  have h (j : Fin (d+1)) : ∃ z, a j = a i * z ∧ (j = i → z = 1) := by
    by_cases e : j = i
    · exact ⟨1,by rw [e,mul_one],fun _ => rfl⟩
    obtain ⟨z,hz⟩ := ha j
    exact ⟨z,hz,fun h' => (e h').elim⟩
  choose b hb using h
  refine ⟨evaluate f U b,primitive f U commutes nil lead b ⟨i,by rw [(hb i).2 rfl]; exact isUnit_one⟩,
    scalar f U commutes b _,?_⟩
  unfold evaluate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [(hb j).1,map_mul,mul_assoc]

#print axioms pair
#print axioms primitive
#print axioms factor

end Graviterra.Hat.Arithmetic.Content

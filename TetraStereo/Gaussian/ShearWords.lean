import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Graviterra — tensor matrices on exterior words

The slot basis has two choices for each of three binary coordinates. An arbitrary
invertible matrix of basis change is allowed. A matrix congruent to the identity
modulo two has no tensor entries crossing N changed slots over ℤ/(2^N).
-/

noncomputable section
namespace Graviterra.Shear
open Matrix Finset

abbrev Site := Bool × Bool × Bool
abbrev Word (m : ℕ) := Fin m → Site
abbrev R (N : ℕ) := ZMod (2^N)
abbrev Mat (N : ℕ) := Matrix Site Site (R N)
abbrev Coords (N m : ℕ) := Word m → R N

variable {N m : ℕ}

@[simp] theorem card_site : Fintype.card Site = 8 := by
  simp [Site]

@[simp] theorem card_word (m : ℕ) : Fintype.card (Word m) = 8^m := by
  rw [Fintype.card_fun, Fintype.card_fin, card_site]

/-- The matrix of the tensor product in the word basis. -/
def tp (m : ℕ) (B : Mat N) : Matrix (Word m) (Word m) (R N) :=
  Matrix.of fun y x => ∏ i, B (y i) (x i)

@[simp] theorem tp_apply (B : Mat N) (y x : Word m) :
    tp m B y x = ∏ i, B (y i) (x i) := rfl

theorem tp_one (N m : ℕ) : tp m (1 : Mat N) = 1 := by
  ext y x
  rw [tp_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst x
    simp
  have h' : ∃ i, y i ≠ x i := Function.ne_iff.mp h
  obtain ⟨i, hi⟩ := h'
  rw [if_neg h]
  exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

theorem tp_mul (m : ℕ) (A B : Mat N) : tp m (A * B) = tp m A * tp m B := by
  ext y x
  rw [tp_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, tp_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.prod_mul_distrib)

/-- Action on the actual ZMod coordinate functions. -/
def run (m : ℕ) (B : Mat N) : AddMonoid.End (Coords N m) where
  toFun := (tp m B).mulVec
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

theorem run_apply (B : Mat N) (v : Coords N m) (y : Word m) :
    run m B v y = ∑ x, tp m B y x * v x := rfl

theorem run_mul (A B : Mat N) (v : Coords N m) :
    run m A (run m B v) = run m (A * B) v := by
  change tp m A *ᵥ (tp m B *ᵥ v) = tp m (A * B) *ᵥ v
  rw [tp_mul, Matrix.mulVec_mulVec]

theorem run_one (v : Coords N m) : run m 1 v = v := by
  change tp m (1 : Mat N) *ᵥ v = v
  rw [tp_one, Matrix.one_mulVec]

theorem run_zero_slots (B : Mat N) (v : Coords N 0) : run 0 B v = v := by
  have h : tp 0 B = 1 := by
    ext y x
    simp [tp_apply, Matrix.one_apply, Subsingleton.elim y x]
  change tp 0 B *ᵥ v = v
  rw [h, Matrix.one_mulVec]

theorem run_succ (B : Mat N) (v : Coords N (m+1)) (i : Site) (u : Word m) :
    run (m+1) B v (Fin.cons i u) =
      ∑ j, B i j * run m B (fun w => v (Fin.cons j w)) u := by
  rw [run_apply, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Site)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [run_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro w _
  change tp (m+1) B (Fin.cons i u) (Fin.cons j w) * v (Fin.cons j w) =
    B i j * (tp m B u w * v (Fin.cons j w))
  simp [tp_apply, Fin.prod_univ_succ, mul_assoc]

/-- A slot operator of the form 1 + 2D. -/
def close (D : Mat N) : Mat N := 1 + (2 : R N) • D

theorem change_basis (B C D : Mat N) (h : B * C = 1) :
    close D * B = B * close (C * D * B) := by
  unfold close
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    ← mul_assoc, ← mul_assoc, h, one_mul]

def changed (y x : Word m) : Finset (Fin m) :=
  Finset.univ.filter fun i => y i ≠ x i

theorem tp_even (D : Mat N) (y x : Word m) :
    (2 : R N) ^ (changed y x).card ∣ tp m (close D) y x := by
  let s := changed y x
  let f : Fin m → R N := fun i => close D (y i) (x i)
  have h : (∏ _i ∈ s, (2 : R N)) ∣ ∏ i ∈ s, f i := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    have hi' : y i ≠ x i := (Finset.mem_filter.mp hi).2
    simp [f, close, Matrix.one_apply, hi']
  rw [Finset.prod_const] at h
  exact h.trans ⟨∏ i ∈ Finset.univ \ s, f i, by
    rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ s)]; rfl⟩

/-- Each slot at which the input and output words differ costs a factor two.
At depth N the product therefore vanishes after N such changes. -/
theorem tp_far (D : Mat N) {y x : Word m} (h : N ≤ (changed y x).card) :
    tp m (close D) y x = 0 := by
  have h' := (pow_dvd_pow (2 : R N) h).trans (tp_even D y x)
  have hz : (2 : R N)^N = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^N)
  rwa [hz, zero_dvd_iff] at h'

#print axioms tp_mul
#print axioms run_succ
#print axioms change_basis
#print axioms tp_far

end Graviterra.Shear
end

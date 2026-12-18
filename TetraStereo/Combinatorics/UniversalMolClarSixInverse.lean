import TetraStereo.Combinatorics.UniversalMolClarSixCertificate

/-! # An integer right inverse for the moment matrix

The lists store sparse columns of twice an inverse. Each
certificate checks all entries in its product with the matrix
of signed differences. The resulting identities hold over ℂ.
-/
namespace TetraStereo.Clar.Six
open Finset Packed
open scoped Classical
noncomputable section
variable {m : ℕ}

abbrev Sparse (m : ℕ) := List (Fin m × ℤ)

def combine (C : Fin m → Collision) (s : Sparse m) (i : Fin m) :=
  (s.map (fun t => t.2 * difference (C t.1) i.val)).sum

def verifyInverse (C : Fin m → Collision) (s : Sparse m) (j : Fin m) :=
  (List.finRange m).all fun i => combine C s i == if i = j then 2 else 0

theorem combined_zero {C : Fin m → Collision} {a : Fin m → ℂ}
    (h : ∀ k, ∑ i, a i * (difference (C k) i.val : ℂ) = 0) (s : Sparse m) :
    ∑ i, a i * (combine C s i : ℂ) = 0 := by
  induction s with
  | nil => simp [combine]
  | cons t s ih =>
    have e (i : Fin m) : combine C (t::s) i = t.2 * difference (C t.1) i.val + combine C s i := by
      simp [combine]
    simp only [e,Int.cast_add,Int.cast_mul,mul_add,sum_add_distrib,ih,add_zero]
    simp only [mul_left_comm (a _) (t.2 : ℂ),←mul_sum,h,mul_zero]

theorem inverse_free {C : Fin m → Collision} {S : Fin m → Sparse m}
    (h : ∀ j, verifyInverse C (S j) j = true) :
    Free (fun (i j : Fin m) => (difference (C j) i.val : ℂ)) := by
  intro a b j
  have z := combined_zero (C := C) b (S j)
  have e := h j
  simp only [verifyInverse,List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq] at e
  rw [sum_eq_single_of_mem j (mem_univ _)] at z
  · simpa [e] using z
  intro i _ p
  simp [e,p]

assert_kernel_only inverse_free
end
end TetraStereo.Clar.Six

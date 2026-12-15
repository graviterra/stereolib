import TetraStereo.Combinatorics.UniversalAtlasResidual

/-!
# From small Gram submatrices to a single vector realization

A pivot consumes one label and removes one dimension. Two labels
remain at dimension zero because a nonzero off-diagonal entry alone
can contradict the zero Gram matrix. No nonsingularity is assumed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open scoped InnerProductSpace

variable {I : Type} {G : I → I → ℝ} {k : ℕ} {xs : List I}

theorem zero_gram (zero : ∀ i ∈ xs, ∀ j ∈ xs, G i j = 0) : FitsGram G k xs := by
  refine ⟨fun _ => 0,fun i hi j hj => ?_⟩
  rw [zero i hi j hj,inner_zero_left]

theorem gram_zero_iff : FitsGram G 0 xs ↔ ∀ i ∈ xs, ∀ j ∈ xs, G i j = 0 := by
  refine ⟨?_,zero_gram⟩
  rintro ⟨p,h⟩ i hi j hj
  have z : p i = 0 := by ext a; exact Fin.elim0 a
  rw [← h i hi j hj,z,inner_zero_left]

theorem no_positive {i j : I} (h : FitsGram G k xs) (hi : i ∈ xs) (hj : j ∈ xs)
    (neg : ¬ 0 < G i i) : G i j = 0 := by
  obtain ⟨p,hp⟩ := h
  have z : p i = 0 := by
    by_contra nz
    apply neg
    rw [← hp i hi i hi,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr nz)
  rw [← hp i hi j hj,z,inner_zero_left]

theorem residual_symm (sym : ∀ i j, G i j = G j i) (a : I) :
    ∀ i j, residual G a i j = residual G a j i := by
  intro i j
  simp only [residual]
  rw [sym i j,sym i a,sym a j,mul_comm]

theorem local_gram (k : ℕ) (sym : ∀ i j, G i j = G j i)
    (h : ∀ ys : List I, ys.length ≤ k+2 → FitsGram G k ys) (xs : List I) :
    FitsGram G k xs := by
  induction k generalizing G with
  | zero =>
    apply zero_gram
    exact fun i _ j _ => gram_zero_iff.mp (h [i,j] le_rfl) i (by simp) j (by simp)
  | succ k ih =>
    by_cases pivot : ∃ a, 0 < G a a
    · obtain ⟨a,pos⟩ := pivot
      apply step_up sym pos
      apply ih (residual_symm sym a)
      intro ys len
      exact step_down (h (a::ys) (by simp only [List.length_cons]; omega)) pos
    apply zero_gram
    intro i _ j _
    exact no_positive (h [i,j] (by simp)) (by simp) (by simp) (fun pos => pivot ⟨i,pos⟩)

assert_kernel_only gram_zero_iff
assert_kernel_only no_positive
assert_kernel_only local_gram
end TetraStereo.Combinatorics.UniversalStereo.Atlas

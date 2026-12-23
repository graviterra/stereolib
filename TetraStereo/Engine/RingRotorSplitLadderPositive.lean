import TetraStereo.Engine.RingRotorSplitLadderBasis

/-! # Adding one bath coordinate by a rank-one positive update -/
set_option autoImplicit false
noncomputable section
open Real Matrix
open scoped RealInnerProductSpace
namespace TetraStereo.Engine.RingSaddle.Spectral.Ladder
variable {n : ℕ}

def link (u : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons 1 u
def extend (q u : Fin n → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  diagonal (Fin.cons 0 q) + vecMulVec (link u) (link u)

theorem apply_extend (q u : Fin n → ℝ) (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (extend q u *ᵥ x) i =
      (Fin.cons 0 q : Fin (n+1) → ℝ) i * x i + link u i * (link u ⬝ᵥ x) := by
  rw [extend,add_mulVec,Pi.add_apply,mulVec_diagonal,vecMulVec_mulVec]
  rfl

theorem quadratic (q u : Fin n → ℝ) (x : Fin (n+1) → ℝ) :
    x ⬝ᵥ (extend q u *ᵥ x) =
      (∑ i : Fin n, q i * x i.succ ^ 2) + (link u ⬝ᵥ x)^2 := by
  rw [extend,add_mulVec,dotProduct_add,vecMulVec_mulVec,dotProduct_smul]
  congr 1
  · unfold dotProduct
    rw [Fin.sum_univ_succ]
    simp only [mulVec_diagonal,Fin.cons_zero,Fin.cons_succ,zero_mul,mul_zero,zero_add]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [dotProduct_comm x,sq]
    rfl

theorem positive {q u : Fin n → ℝ} (hp : ∀ i, 0 < q i) : (extend q u).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial,extend,transpose_add,diagonal_transpose,
      transpose_vecMulVec]
  intro x hx
  rw [star_trivial,quadratic]
  by_cases h : ∃ i : Fin n, x i.succ ≠ 0
  · obtain ⟨i,hi⟩ := h
    refine add_pos_of_pos_of_nonneg ?_ (sq_nonneg _)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos (hp i) (sq_pos_of_ne_zero hi)⟩
  push Not at h
  have hx' : x 0 ≠ 0 := by
    intro h₀
    exact hx (funext fun i => Fin.cases h₀ h i)
  have hu : link u ⬝ᵥ x = x 0 := by
    rw [dotProduct,Fin.sum_univ_succ]
    simp [link,h]
  rw [hu]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp i).le (sq_nonneg _)) (sq_pos_of_ne_zero hx')

assert_kernel_only positive
end TetraStereo.Engine.RingSaddle.Spectral.Ladder

import TetraStereo.Combinatorics.UniversalChoiceStress

/-!
# Certificates from rational Schur elimination

Supply the list of positive pivots, omitting zero rows. The successful
trace condition checks the pivot signs and zero final residual matrix.
The outer-product checker accepts every such trace, without assuming
a triangular representation, an index order, or a rank bound.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Stress

variable {I E : Type}

def schur (m : I → I → ℚ) (i a b : I) :=
  m a b - m i a * m i b / m i i

def pivots (m : I → I → ℚ) : List I → List (ℚ × (I → ℚ))
  | [] => []
  | i :: xs => (m i i,fun j => m i j / m i i) :: pivots (schur m i) xs

def success (m : I → I → ℚ) : List I → Prop
  | [] => ∀ i j, m i j = 0
  | i :: xs => 0 < m i i ∧ success (schur m i) xs

abbrev Factors (I : Type) := List (ℚ × (I → ℚ))

def diagonal (f : Factors I) (i : Fin f.length) := (f.get i).1
def rows (f : Factors I) (i : Fin f.length) := (f.get i).2

private theorem expand (f : Factors I) (d : ℚ) (u : I → ℚ) (a b : I) :
    matrix (diagonal ((d,u)::f)) (rows ((d,u)::f)) a b =
      d * u a * u b + matrix (diagonal f) (rows f) a b := by
  simp only [matrix,diagonal,rows,List.length_cons,Fin.sum_univ_succ]
  rfl

theorem factorization {m : I → I → ℚ} {xs : List I} (h : success m xs) :
    (∀ k, 0 < diagonal (pivots m xs) k) ∧
    m = matrix (diagonal (pivots m xs)) (rows (pivots m xs)) := by
  induction xs generalizing m with
  | nil =>
    rw [success] at h
    constructor
    · intro k
      exact Fin.elim0 k
    funext a b
    simp [pivots,matrix,h]
  | cons i xs ih =>
    rw [success] at h
    obtain ⟨hp,he⟩ := ih h.2
    rw [pivots]
    constructor
    · intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact h.1
      exact hp j
    funext a b
    rw [expand,← he,schur,mul_div_cancel₀ _ h.1.ne',← mul_div_assoc,add_sub_cancel]

theorem check_pivots [Fintype I] [DecidableEq I] [Fintype E]
    {w : E → ℚ} {edges : E → I × I} {xs : List I}
    (h : success (laplacian w edges) xs) :
    let f := pivots (laplacian w edges) xs
    check w edges (diagonal f) (rows f) = true :=
  check_iff.mpr (factorization h)

assert_kernel_only factorization
assert_kernel_only check_pivots

end TetraStereo.Combinatorics.Universal.Choice.Stress

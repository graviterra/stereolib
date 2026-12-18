import TetraStereo.Combinatorics.UniversalMolClarTorusSingle

/-! # A two-by-two positivity criterion in the one-block labeling

An explicit triangular factor proves sufficiency throughout the closed
disk, including its rank-one boundary.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_apply density_pos)
open scoped Matrix ComplexOrder
variable {p q : ℝ} {z : ℂ}

def block (p q : ℝ) (z : ℂ) : Matrix (Label 1) (Label 1) ℂ :=
  Matrix.of fun i j => if i 0 then if j 0 then q else conj z else if j 0 then z else p

theorem block_diag (p q : ℝ) (z : ℂ) (s : Label 1) :
    block p q z s s = if s 0 then (q : ℂ) else (p : ℂ) := by
  simp [block]
  split <;> simp_all

theorem disk_bound (m : (block p q z).PosSemidef) : Complex.normSq z ≤ p*q := by
  let e : Fin 2 → Label 1 := ![origin 1,last]
  have t := (m.submatrix e).det_nonneg
  rw [Matrix.det_fin_two] at t
  change (0:ℂ) ≤ (p:ℂ) * (q:ℂ) - z * conj z at t
  rw [Complex.mul_conj,← Complex.ofReal_mul,← Complex.ofReal_sub] at t
  exact sub_nonneg.mp (by simpa using t.1)

def lowerFactor (p q : ℝ) (z : ℂ) : Ens (Label 1) 2 :=
  fun i => if i 0 then ![conj z / Real.sqrt p, (Real.sqrt (q - Complex.normSq z/p) : ℂ)]
    else ![(Real.sqrt p : ℂ),0]

theorem block_factor (a : 0 < p) (b : Complex.normSq z ≤ p*q) :
    block p q z = density (lowerFactor p q z) := by
  have n : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr a).ne'
  have m : 0 ≤ q - Complex.normSq z/p :=
    sub_nonneg.mpr ((div_le_iff₀ a).mpr (by rwa [mul_comm q]))
  ext s t
  by_cases k : s = t
  · subst t
    rw [block_diag,density_apply,Support.row_mass,Fin.sum_univ_two]
    by_cases j : s 0
    · simp only [lowerFactor,j,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,
        map_div₀,Complex.normSq_conj,Complex.normSq_ofReal,Real.mul_self_sqrt a.le,
        Real.mul_self_sqrt m]
      ring_nf
    · simp [lowerFactor,j,Complex.normSq_ofReal,Real.mul_self_sqrt a.le]
  have u : s 0 ≠ t 0 := fun w => k (funext fun j => by rw [Subsingleton.elim j 0,w])
  rw [density_apply,Inertia.gram,Fin.sum_univ_two]
  unfold lowerFactor block
  cases i : s 0 <;> cases j : t 0 <;>
    simp_all [Matrix.of_apply,mul_div_cancel₀]

theorem block_positive (a : 0 < p) :
    (block p q z).PosSemidef ↔ Complex.normSq z ≤ p*q := by
  refine ⟨disk_bound,fun t => ?_⟩
  rw [block_factor a t]
  exact density_pos _

theorem block_of_diagonal {M : Matrix (Label 1) (Label 1) ℂ} (m : M.PosSemidef)
    (d : ∀ s : Label 1, M s s = if s 0 then (q : ℂ) else (p : ℂ)) :
    M = block p q (M (origin 1) last) := by
  ext s t
  rcases one_label s with rfl|rfl <;> rcases one_label t with rfl|rfl
  · exact d _
  · rfl
  · exact (m.isHermitian.apply _ _).symm
  · exact d _

assert_kernel_only disk_bound
assert_kernel_only block_factor
assert_kernel_only block_positive
assert_kernel_only block_of_diagonal
end
end TetraStereo.Clar.Torus

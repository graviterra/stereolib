import TetraStereo.Combinatorics.UniversalChoiceStressEnergy

/-!
# A graph-independent positive stress checker and residual bounds

Certificate rows may come from rational Schur elimination or any other
source. Every multiplier must be positive. The checker compares every
coefficient against the original signed Laplacian, including its
diagonal. This checks the certificate independently of pivot order.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Stress

open scoped InnerProductSpace

variable {I E J : Type} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq I] [Fintype E] [Fintype J]

def check (w : E → ℚ) (edges : E → I × I) (d : J → ℚ) (u : J → I → ℚ) :=
  decide ((∀ j, 0 < d j) ∧ ∀ i k, laplacian w edges i k = matrix d u i k)

variable {w : E → ℚ} {edges : E → I × I} {d : J → ℚ} {u : J → I → ℚ}

theorem check_iff : check w edges d u = true ↔
    (∀ j, 0 < d j) ∧ laplacian w edges = matrix d u := by
  simp only [check,decide_eq_true_eq,funext_iff]

variable (h : check w edges d u = true)
include h

theorem decompose (p : I → V) :
    total w edges p = ∑ j, (d j:ℝ) * ‖read (u j) p‖^2 := by
  rw [distance_energy,(check_iff.mp h).2,energy]

theorem contribution (p : I → V) (j : J) :
    (d j:ℝ) * ‖read (u j) p‖^2 ≤ total w edges p := by
  rw [decompose h]
  apply Finset.single_le_sum _ (Finset.mem_univ j)
  intro k _
  have hd : 0 < (d k:ℝ) := by exact_mod_cast (check_iff.mp h).1 k
  exact mul_nonneg hd.le (sq_nonneg _)

theorem residual {p : I → V} {ε : ℝ} (bound : total w edges p ≤ ε) (j : J) :
    ‖read (u j) p‖^2 ≤ ε / (d j:ℝ) := by
  have hd : 0 < (d j:ℝ) := by exact_mod_cast (check_iff.mp h).1 j
  rw [le_div_iff₀ hd,mul_comm]
  exact (contribution h p j).trans bound

theorem forced {p : I → V} (bound : total w edges p ≤ 0) (j : J) :
    read (u j) p = 0 := by
  have z := residual h bound j
  rw [zero_div] at z
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _)))

theorem exact_iff (p : I → V) :
    total w edges p = 0 ↔ ∀ j, read (u j) p = 0 := by
  refine ⟨fun z => forced h z.le,?_⟩
  intro hz
  simp [decompose h,hz]

/-- Translation invariance of the signed sum forces each certified
row to sum to zero. No affine normalization assumption is needed. -/
theorem affine (j : J) : ∑ i, u j i = 0 := by
  have z := forced h (p := fun _ => (1:ℝ)) (by simp [total]) j
  simp only [read,smul_eq_mul,mul_one] at z
  exact_mod_cast z

theorem nonnegative (p : I → V) : 0 ≤ total w edges p := by
  rw [decompose h]
  apply Finset.sum_nonneg
  intro j _
  have hd : 0 < (d j:ℝ) := by exact_mod_cast (check_iff.mp h).1 j
  exact mul_nonneg hd.le (sq_nonneg _)

assert_kernel_only check_iff
assert_kernel_only decompose
assert_kernel_only contribution
assert_kernel_only residual
assert_kernel_only forced
assert_kernel_only exact_iff
assert_kernel_only affine
assert_kernel_only nonnegative

end TetraStereo.Combinatorics.Universal.Choice.Stress

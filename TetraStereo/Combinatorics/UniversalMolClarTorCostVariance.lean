import TetraStereo.Combinatorics.UniversalMolClarTorCostSettings

/-! # Collective spin balance from pair correlations

The diagonal second moment is a sum of two-site correlations.
The same calculation in the common X basis certifies membership
in the zero-magnetization sector there, even though only two
physical X spins at a time are charged.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Support
variable {J : Type*} [Fintype J] [DecidableEq J] {i n : ℕ}

def zPair (j k : J) : Quantum.Word J := if j = k then fun _ => one else both j k Z
def xPair (j k : J) : Quantum.Word J := if j = k then fun _ => one else both j k X

omit [Fintype J] in
theorem pair_z (j k : J) : ZWord (zPair j k) := by
  intro l
  by_cases d : j = k
  · simp [zPair,d]
  simp only [zPair,if_neg d,both]
  split <;> simp

theorem z_value (j k : J) (x : Spin J) :
    matrix (zPair j k) x x = conj (Support.parity (x j)) * Support.parity (x k) := by
  by_cases d : j = k
  · rw [zPair,if_pos d,matrix_one,d]
    cases x k <;> simp [eye,Support.parity]
  rw [zPair,if_neg d,pair_entry d]
  cases x j <;> cases x k <;> simp [Support.parity,entry,sign]

theorem z_read (A : Ens (Spin J) i) (j k : J) : read A (matrix (zPair j k)) =
    ∑ x, gram A x x * (conj (Support.parity (x j)) * Support.parity (x k)) := by
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem x (mem_univ _),z_value]
  intro y _ n
  rw [diagonal_matrix (pair_z j k) x y n.symm,mul_zero]

theorem x_read (A : Ens (Spin J) i) (j k : J) :
    read (xSetting A) (matrix (zPair j k)) = read A (matrix (xPair j k)) := by
  have g : selects (fun _ : J => X) (fun _ => xGate) := fun _ => ⟨gate_ortho,gate_axis⟩
  have e : restrict (fun _ => X) (zPair j k) = xPair j k := by
    funext l
    by_cases d : j = k
    · simp [restrict,zPair,xPair,d]
    simp only [restrict,zPair,xPair,if_neg d,both]
    split <;> rfl
  rw [xSetting,power,compress,rotate g (pair_z j k),e]

def zSecond (A : Ens (Spin J) i) : ℝ :=
  ∑ x, (∑ j, Complex.normSq (A x j)) * Complex.normSq (magnet x)

theorem second_sum (A : Ens (Spin J) i) :
    (zSecond A : ℂ) = ∑ j, ∑ k, read A (matrix (zPair j k)) := by
  simp only [zSecond,Complex.ofReal_sum,Complex.ofReal_mul,z_read]
  conv_rhs =>
    enter [2,j]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Complex.normSq_eq_conj_mul_self,← Complex.ofReal_sum,← row_mass]
  simp only [magnet,map_sum,sum_mul,mul_sum]
  rw [sum_comm]

theorem second_zero {A : Ens (Spin J) i} :
    zSecond A = 0 ↔ Only (fun x => magnet x = 0) A := by
  have h (x : Spin J) (_ : x ∈ univ) :
      0 ≤ (∑ j, Complex.normSq (A x j)) * Complex.normSq (magnet x) :=
    mul_nonneg (sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rw [zSecond,sum_eq_zero_iff_of_nonneg h]
  simp only [Only,mem_univ,forall_true_left,row_mass,Ne,Complex.ofReal_eq_zero,
    mul_eq_zero,Complex.normSq_eq_zero]
  exact forall_congr' fun _ => or_iff_not_imp_left

theorem transfer_x {A : Ens (Spin J) i} {B : Ens (Spin J) n}
    (d : ∀ j k, read A (matrix (xPair j k)) = read B (matrix (xPair j k)))
    (p : Only (fun x => magnet x = 0) (xSetting A)) :
    Only (fun x => magnet x = 0) (xSetting B) := by
  apply second_zero.mp
  rw [← second_zero.mpr p]
  apply Complex.ofReal_injective
  rw [second_sum,second_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [x_read,x_read,d]

assert_kernel_only transfer_x
end
end TetraStereo.Clar.TorCost

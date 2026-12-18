import TetraStereo.Combinatorics.UniversalMolClarSpectralExamples

/-! # The actual projector onto a fixed cover

Each ring code has column norm squared eight. The attached
singlets have norm one. Their product matrix therefore has
a scaled adjoint as its left inverse, with no dependence on
the number of fixed dimers.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {J D : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] {i j : ℕ}

abbrev PhysicalOp (J D : Type*) := Matrix (Lab J D) (Lab J D) ℂ

def encoder (J D : Type*) [Fintype J] [Fintype D] : Matrix (Lab J D) (Spin J) ℂ :=
  Matrix.of fun x a => power J Ring.V a x.1 * tailKet D x.2

def decoder (J D : Type*) [Fintype J] [Fintype D] : Matrix (Spin J) (Lab J D) ℂ :=
  ((8 : ℂ)^Fintype.card J)⁻¹ • (encoder J D)ᴴ

def projector (J D : Type*) [Fintype J] [DecidableEq J] [Fintype D] : PhysicalOp J D :=
  encoder J D * decoder J D

def enlarge (D : Type*) [Fintype D] (M : Operator J) : PhysicalOp J D :=
  encoder J D * M * (encoder J D)ᴴ

def Supported (M : PhysicalOp J D) := projector J D * M = M

theorem encoder_gram :
    (encoder J D)ᴴ * encoder J D =
      (8 : ℂ)^Fintype.card J • (1 : Operator J) := by
  ext a b
  have h := congrFun (congrFun (ortho_power (J := J) Ring.ortho).2 a) b
  rw [pull,form_eye,scaled] at h
  have n := tail_norm (D := D)
  rw [form_eye] at n
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  have e : eye a b = (if a = b then 1 else 0) := by by_cases t : a = b <;> simp [eye,t]
  rw [← e]
  rw [← h]
  conv_rhs => rw [← mul_one (∑ x, _),← n]
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [encoder,Matrix.conjTranspose_apply,Matrix.of_apply,StarMul.star_mul,starRingEnd_apply]
  ring

theorem left_inverse :
    decoder J D * encoder J D = (1 : Operator J) := by
  rw [decoder,Matrix.smul_mul,encoder_gram,inv_smul_smul₀]
  exact pow_ne_zero _ (by norm_num)

omit [DecidableEq D] in
theorem projector_hermitian : (projector J D).IsHermitian := by
  rw [Matrix.IsHermitian,projector,decoder,Matrix.mul_smul,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp

theorem projector_idem : projector J D * projector J D = projector J D := by
  rw [projector,← Matrix.mul_assoc, Matrix.mul_assoc (encoder J D),left_inverse,Matrix.mul_one]

omit [DecidableEq D] in
theorem amplitude_prepare (A : Ens (Spin J) i) :
    amplitude (prepare D A) = encoder J D * amplitude A := by
  ext x y
  simp only [amplitude,Matrix.of_apply,prepare,attach,encode,lift,Quantum.ket,
    Matrix.mul_apply,encoder,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq D] in
theorem density_prepare (A : Ens (Spin J) i) :
    density (prepare D A) = enlarge D (density A) := by
  rw [density_mul,density_mul,amplitude_prepare,Matrix.conjTranspose_mul,enlarge]
  simp only [Matrix.mul_assoc]

theorem trace_enlarge (M : Operator J) :
    (enlarge D M).trace = 8^Fintype.card J * M.trace := by
  rw [enlarge,Matrix.trace_mul_comm,← Matrix.mul_assoc,encoder_gram,Matrix.smul_mul,
    Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]

theorem supported_enlarge (M : Operator J) : Supported (enlarge D M) := by
  rw [Supported,enlarge,projector,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (encoder J D) (decoder J D),left_inverse,Matrix.mul_one]

assert_kernel_only encoder_gram
assert_kernel_only left_inverse
assert_kernel_only projector_hermitian
assert_kernel_only projector_idem
assert_kernel_only density_prepare
assert_kernel_only trace_enlarge
assert_kernel_only supported_enlarge
end
end TetraStereo.Clar.Quantum.Spectral

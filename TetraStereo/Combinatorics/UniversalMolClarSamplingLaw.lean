import TetraStereo.Combinatorics.UniversalMolClarXYZDecoder

/-! # Finite probability laws and independent repetitions of a physical experiment -/
namespace TetraStereo.Clar.Sampling
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Quantum Product
variable {Y : Type*} [Fintype Y] {p : Y → ℝ} {j n : ℕ} {w : Y → ℂ} {μ : ℂ} {K : ℝ}

structure Law (p : Y → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

def iid (p : Y → ℝ) (n : ℕ) (y : Fin n → Y) : ℝ := ∏ i, p (y i)

def prepend (z : Y) (y : Fin n → Y) := Fin.cons (α := fun _ => Y) z y

theorem decompose (F : (Fin (n+1) → Y) → ℝ) :
    (∑ y, F y) = ∑ y : Fin n → Y, ∑ z, F (prepend z y) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Y)),Fintype.sum_prod_type,sum_comm]
  rfl

omit [Fintype Y] in
theorem first (p : Y → ℝ) (z : Y) (y : Fin n → Y) :
    iid p (n+1) (prepend z y) = iid p n y * p z := by
  rw [iid,Fin.prod_univ_succ,mul_comm]
  simp [prepend,iid]

theorem Law.product (h : Law p) (n : ℕ) : Law (iid p n) := by
  refine ⟨fun y => prod_nonneg fun _ _ => h.nonneg _,?_⟩
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    rw [decompose]
    simp only [first,←mul_sum,h.total,mul_one,ih]

variable {I : Type*} [Fintype I] {E : I → I → Prop} {A : Ens (Bits I) j}

theorem physical (c : Chart E) (a : Quantum.read A eye = 1) : Law (XYZ.frequency c A) := by
  refine ⟨fun z => sum_nonneg fun _ _ => Complex.normSq_nonneg _,?_⟩
  have h : Mirror.Unitary (Mirror.analyse (XYZ.setting c)) :=
    Mirror.tensor _ (Mirror.local_axes (XYZ.physical_basis c))
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one,←a,read_sum]
  unfold XYZ.frequency Protocol.frequency
  rw [sum_comm,Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [←read_vector,h.total,Complex.ofReal_sum]
  exact sum_congr rfl fun z _ => by
    rw [Complex.normSq_eq_conj_mul_self,Mirror.amplitude (XYZ.physical_basis c)];rfl

assert_kernel_only Law.product
assert_kernel_only physical
end
end TetraStereo.Clar.Sampling

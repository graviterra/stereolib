import TetraStereo.Combinatorics.UniversalMolClarXYZStable
import TetraStereo.Combinatorics.UniversalMolClarXYZMinimum
import TetraStereo.Combinatorics.UniversalMolClarMirrorBasis

/-! # A lower bound on the common reference probability -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Product Quantum
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}

def size (c : Chart E) (P : Drawing E) (z : Bits I) := ‖dot (setting c z) (code E P)‖

theorem max_at (c : Chart E) (P : Drawing E) (z : Bits I) :
    size c P z ≤ size c P (anchor I) := by
  have g : response c (anchor I) P ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ _ => away (by simp [anchor]))
  simp only [size,code,bond_outcome,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases k : response c z P = 0
  · change ‖response c z P‖ ≤ _
    rw [k,norm_zero]
    exact norm_nonneg _
  exact (response_mod k g).le

theorem total_size (c : Chart E) (P : Drawing E) : ∑ z, (size c P z)^2 = 1 := by
  have h : Mirror.Unitary (Mirror.analyse (setting c)) :=
    Mirror.tensor _ (Mirror.local_axes (physical_basis c))
  have eq := h.total (code E P)
  rw [read_vector,code,Bonds.bond_norm] at eq
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one,eq,Complex.ofReal_sum]
  apply sum_congr rfl
  intro z _
  rw [Mirror.amplitude (physical_basis c),size,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rfl

theorem card_bits (I : Type*) [Fintype I] :
    Fintype.card (Bits I) = 4 ^ Fintype.card I := by
  simp [Bits,Sites,pow_add,←mul_pow]

theorem minimum_entry (c : Chart E) (P : Drawing E) :
    1 ≤ 4 ^ Fintype.card I * (size c P (anchor I))^2 := by
  have e := sum_le_sum (s := univ) (fun z _ => pow_le_pow_left₀ (show 0 ≤ size c P z from norm_nonneg _)
    (max_at c P z) 2)
  rw [total_size,sum_const,card_univ,card_bits,nsmul_eq_mul] at e
  simpa using e

theorem reference (c : Chart E) (d : Pair E) :
    1 ≤ 4 ^ Fintype.card I * ‖probe E (projection c (anchor I)) d‖ := by
  change 1 ≤ _ * ‖form (code E d.2) (code E d.1) (effect (setting c (anchor I)))‖
  rw [form_effect,norm_mul,Complex.norm_conj]
  change 1 ≤ _ * (size c d.2 (anchor I) * size c d.1 (anchor I))
  have t (P Q : Drawing E) (h : size c P (anchor I) ≤ size c Q (anchor I)) :
      1 ≤ 4 ^ Fintype.card I * (size c P (anchor I) * size c Q (anchor I)) := by
    have r := minimum_entry c P
    rw [sq] at r
    exact r.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (norm_nonneg _))
      (by positivity))
  rcases le_total (size c d.2 (anchor I)) (size c d.1 (anchor I)) with h|h
  · exact t _ _ h
  rw [mul_comm (size c d.2 _)]
  exact t _ _ h

assert_kernel_only total_size
assert_kernel_only reference
end
end TetraStereo.Clar.XYZ

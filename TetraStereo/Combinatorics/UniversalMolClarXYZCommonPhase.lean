import TetraStereo.Combinatorics.UniversalMolClarXYZTesting

/-! # The ordinary quantum overlap and the two quadratures -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Quantum Product
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}
def overlap (P Q : Drawing E) := (pull (code E) eye P Q).re

theorem integrated (c : Chart E) (P Q : Drawing E) :
    (∑ z, interference c P Q z) = pull (code E) eye P Q := by
  have h : Mirror.Unitary (Mirror.analyse (setting c)) :=
    Mirror.tensor _ (Mirror.local_axes (physical_basis c))
  rw [pull,←h.pairing,form_eye]
  apply sum_congr rfl
  intro z _
  simp only [Mirror.amplitude (physical_basis c),interference]

theorem real_overlap (P Q : Drawing E) : pull (code E) eye P Q = (overlap P Q : ℂ) := by
  have e : conj (pull (code E) eye P Q) = pull (code E) eye P Q := by
    simp only [pull,code,form_eye,map_sum,map_mul,Star.bond_real]
  have t := congrArg Complex.im e
  rw [Complex.conj_im] at t
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im];linarith

theorem integrated_parts (c : Chart E) (P Q : Drawing E) :
    (∑ z, (interference c P Q z).re) = overlap P Q ∧ (∑ z, (interference c P Q z).im) = 0 := by
  rw [←Complex.re_sum,←Complex.im_sum,integrated,real_overlap];simp

theorem quantum_bound (c : Chart E) (n : P ≠ Q) :
    |overlap P Q| ≤ affinity c P Q / 2 := by
  rw [←(integrated_parts c P Q).1,←(halves c n).1]
  exact abs_sum_le_sum_abs _ _

theorem at_most_one (c : Chart E) (P Q : Drawing E) : affinity c P Q ≤ 1 := by
  rw [affinity_closed]
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

assert_kernel_only integrated
assert_kernel_only real_overlap
assert_kernel_only quantum_bound
end
end TetraStereo.Clar.XYZ

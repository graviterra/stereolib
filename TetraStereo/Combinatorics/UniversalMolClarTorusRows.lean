import TetraStereo.Combinatorics.UniversalMolClarTorusSampling

/-! # Explicit r²-row test

Use every coordinate vector, then both real and imaginary equal-weight
superpositions for every unordered pair. Their diagonal evaluations
determine all r² complex matrix entries without a Hermitian restriction.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open scoped Matrix
open Quantum
variable {r : ℕ}

def rowForm (v : Fin r → ℂ) (M : Square r) : ℂ :=
  ∑ j, (∑ i, v i * M i j) * conj (v j)

theorem sample_row {h : ℕ} (X : Rows h r) (M : Square r) (s : Label h) :
    sample X M s = rowForm (X s) M := by
  simp only [sample_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,starRingEnd_apply,rowForm]

theorem row_scale (a : ℂ) (v : Fin r → ℂ) (M : Square r) :
    rowForm (a • v) M = (Complex.normSq a : ℂ) * rowForm v M := by
  simp only [rowForm,Pi.smul_apply,smul_eq_mul,map_mul,Complex.normSq_eq_conj_mul_self,
    sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def singleRow (i : Fin r) (k : Fin r) : ℂ := if k = i then 1 else 0
def doubleRow (i j : Fin r) (c : ℂ) (k : Fin r) : ℂ :=
  (if k = i then Dimer.d else 0) + if k = j then c*Dimer.d else 0

theorem single_form (M : Square r) (i : Fin r) : rowForm (singleRow i) M = M i i := by
  simp [rowForm,singleRow,ite_mul,mul_ite]

theorem double_form (M : Square r) (i j : Fin r) (c : ℂ) :
    rowForm (doubleRow i j c) M = Dimer.d * Dimer.d *
      (M i i + c * M j i + (M i j + c * M j j) * conj c) := by
  have t (s : Fin r) :
      ∑ k, doubleRow i j c k * M k s = Dimer.d * M i s + c * Dimer.d * M j s := by
    simp [doubleRow,add_mul,sum_add_distrib,ite_mul]
  simp only [rowForm,t]
  simp [apply_ite (starRingEnd ℂ),doubleRow,mul_add,sum_add_distrib,mul_ite]
  ring

def probe (i j : Fin r) : Fin r → ℂ :=
  if i = j then singleRow i else if i < j then doubleRow i j 1 else doubleRow j i Complex.I

theorem diagonal_probe (M : Square r) (i : Fin r) : rowForm (probe i i) M = M i i := by
  rw [probe,if_pos rfl,single_form]

theorem probes_unit (i j : Fin r) : rowForm (probe i j) 1 = 1 := by
  by_cases e : i = j
  · rw [e,diagonal_probe,Matrix.one_apply_eq]
  unfold probe
  rw [if_neg e]
  split
  · norm_num [double_form,Dimer.d_sq,Matrix.one_apply,e,Ne.symm e]
  · norm_num [double_form,Dimer.d_sq,Matrix.one_apply,e,Ne.symm e,Complex.I_mul_I]

private theorem pair_test (M : Square r) (z : ∀ i j, rowForm (probe i j) M = 0)
    {i j : Fin r} (lt : i < j) : M i j = 0 ∧ M j i = 0 := by
  have d (k) : M k k = 0 := (diagonal_probe M k).symm.trans (z k k)
  have a := z i j
  have b := z j i
  rw [probe,if_neg lt.ne,if_pos lt,double_form,d i,d j] at a
  rw [probe,if_neg lt.ne',if_neg (not_lt.mpr lt.le),double_form,d i,d j] at b
  have u := mul_ne_zero Dimer.d_ne Dimer.d_ne
  replace a := (mul_eq_zero.mp a).resolve_left u
  replace b := (mul_eq_zero.mp b).resolve_left u
  simp only [one_mul,mul_zero,zero_add,add_zero,map_one,mul_one] at a
  simp only [mul_zero,zero_add,add_zero,Complex.conj_I,mul_neg,← sub_eq_add_neg] at b
  rw [mul_comm,← sub_mul] at b
  have e := sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_right Complex.I_ne_zero)
  rw [e,← two_mul] at a
  have g := (mul_eq_zero.mp a).resolve_left two_ne_zero
  exact ⟨g,e.trans g⟩

theorem probes_separate (M : Square r) (z : ∀ i j, rowForm (probe i j) M = 0) : M = 0 := by
  ext i j
  rcases lt_trichotomy i j with l|e|g
  · exact (pair_test _ z l).1
  · exact e ▸ ((diagonal_probe M j).symm.trans (z j j))
  · exact (pair_test _ z g).2

assert_kernel_only row_scale
assert_kernel_only probes_unit
assert_kernel_only probes_separate
end
end TetraStereo.Clar.Torus

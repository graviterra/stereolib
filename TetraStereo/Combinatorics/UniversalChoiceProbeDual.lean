import TetraStereo.Combinatorics.UniversalChoiceProbeSharp
import TetraStereo.Combinatorics.UniversalChoiceDualCriterion
import Mathlib.Tactic.FinCases

/-! # Every dimension-independent upper certificate fails on the six-site data

The scalar search and the fixed-dimensional rate algorithm give
different answers on the same observations. This separates their
mathematical specifications, independently of numerical tolerances.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Probe
open Dimension Dual

abbrev Edge := Fin 12
def pairs : Edge → Atom × Atom :=
  ![(1,0),(2,0),(3,0),(4,0),(5,0),(1,2),(1,3),(1,4),(1,5),(2,3),(3,4),(2,5)]

def values : Edge → ℚ := ![1,1,1,1,1,2,2,2,2,2,2,2]

theorem identical : observations =
    (List.finRange 12).map fun i => delta (pairs i).1 (pairs i).2 (values i) := by
  rfl

theorem at_reference {n : ℕ} {p : Fin 6 → Space n} (h : Recorded 0 p) (m : Edge) :
    ‖p (pairs m).1 - p (pairs m).2‖^2 = (values m : ℝ) := by
  obtain ⟨oz,oa,ob,oc,od,za,zb,zc,zd,ab,bc,ad⟩ := h
  simp only [UnitSq,TwoSq,abs_nonpos_iff,sub_eq_zero] at *
  fin_cases m <;> first
    | exact oz.trans Rat.cast_one.symm
    | exact oa.trans Rat.cast_one.symm
    | exact ob.trans Rat.cast_one.symm
    | exact oc.trans Rat.cast_one.symm
    | exact od.trans Rat.cast_one.symm
    | norm_num [pairs,values]; assumption

theorem dimension_gap (K : ℝ) :
    ¬ ∃ w, Controls pairs (4,5) 1 (fun i => (values i : ℝ)) 2 K w := by
  rintro ⟨w,h⟩
  have le := (h.predict (lift (-1))).1
  have eq := h.1
  simp only [one_mul,antipodal.2.2,at_reference antipodal.1,eq] at le
  norm_num at le

theorem search_fails (K : ℚ) :
    search atoms (List.finRange 12) pairs (4,5) 1 values 2 K = none := by
  rw [search_none full (fun m => List.mem_finRange m)]
  simpa only [Rat.cast_one,Rat.cast_ofNat] using dimension_gap K

assert_kernel_only identical
assert_kernel_only at_reference
assert_kernel_only dimension_gap
assert_kernel_only search_fails
end TetraStereo.Combinatorics.Universal.Choice.Probe

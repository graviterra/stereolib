import TetraStereo.Combinatorics.UniversalMolValenceCrystalRead

/-!
# The second local parity in the same crystal

The four ligands of C4 in SMILES order are C3, C17, C11, C5.
The compiler uses C5 as the origin, so its own four-site array
starts with C5. Fractional coordinates and standard uncertainties
come from the same table as those at S1. Here too each coordinate
may vary independently by up to three reported standard uncertainties.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Crystal.Carbon
open HexagonStrip
noncomputable section

def reported : Fin 4 → V :=
  ![!₂[35350,44050,59971], !₂[13500,43900,50523],
    !₂[33310,34560,42483], !₂[22540,25220,58256]]

def uncertainty : Fin 4 → V :=
  ![!₂[20,20,15], !₂[20,20,16], !₂[20,20,16], !₂[20,20,16]]

def Box (p : Fin 4 → V) : Prop :=
  ∀ i j, |p i j - reported i j| ≤ 3 * uncertainty i j

theorem observed : volume reported = 7592125382100 := by
  norm_num [volume,det,reported,Matrix.cons_val_two,Matrix.cons_val_three]

theorem reported_mem : Box reported := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [uncertainty]

private theorem robust {a b c : V}
    (x : 21730 ≤ -a 0 ∧ -a 0 ≤ 21970) (y : 30 ≤ -a 1 ∧ -a 1 ≤ 270)
    (z : 9355 ≤ -a 2 ∧ -a 2 ≤ 9541)
    (r : 1920 ≤ -b 0 ∧ -b 0 ≤ 2160) (s : 9370 ≤ -b 1 ∧ -b 1 ≤ 9610)
    (t : 17395 ≤ -b 2 ∧ -b 2 ≤ 17581)
    (u : 12690 ≤ -c 0 ∧ -c 0 ≤ 12930) (v : 18710 ≤ -c 1 ∧ -c 1 ≤ 18950)
    (w : 1622 ≤ -c 2 ∧ -c 2 ≤ 1808) :
    7300000000000 < det a b c ∧ det a b c < 7900000000000 := by
  have h₁ := triple x s w (by norm_num) (by norm_num) (by norm_num)
  have h₂ := triple x t v (by norm_num) (by norm_num) (by norm_num)
  have h₃ := triple y t u (by norm_num) (by norm_num) (by norm_num)
  have h₄ := triple y r w (by norm_num) (by norm_num) (by norm_num)
  have h₅ := triple z r v (by norm_num) (by norm_num) (by norm_num)
  have h₆ := triple z s u (by norm_num) (by norm_num) (by norm_num)
  unfold det
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem bounds {p : Fin 4 → V} (h : Box p) :
    7300000000000 < volume p ∧ volume p < 7900000000000 := by
  have a := abs_le.mp (h 0 0)
  have b := abs_le.mp (h 0 1)
  have c := abs_le.mp (h 0 2)
  have d := abs_le.mp (h 1 0)
  have e := abs_le.mp (h 1 1)
  have f := abs_le.mp (h 1 2)
  have g := abs_le.mp (h 2 0)
  have i := abs_le.mp (h 2 1)
  have j := abs_le.mp (h 2 2)
  have k := abs_le.mp (h 3 0)
  have l := abs_le.mp (h 3 1)
  have m := abs_le.mp (h 3 2)
  norm_num [reported,uncertainty,Matrix.cons_val_two,Matrix.cons_val_three] at a b c d e f g i j k l m
  apply robust <;> simp only [PiLp.sub_apply] <;> constructor <;> linarith

theorem positive {a b c : ℝ} {p : Fin 4 → V}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : Box p) :
    0 < volume (cartesian a b c p) := by
  rw [converted]
  exact mul_pos (by positivity) (lt_trans (by norm_num) (bounds hp).1)

assert_kernel_only observed
assert_kernel_only reported_mem
assert_kernel_only bounds
assert_kernel_only positive

end
end TetraStereo.Combinatorics.UniversalStereo.Valence.Crystal.Carbon

import TetraStereo.Combinatorics.HexagonStrip

/-!
# Local orientation in the reported crystal of a cyclic sulfoxide

Gall et al., Acta Cryst. E (2018), DOI 10.1107/S2056989018014366,
structure 1 (CCDC 1872666). The four site labels are S1, O2, C2, C10
in that order. Fractional coordinates and standard uncertainties from
the article's supporting table are multiplied by 100000.

The box is an explicit sensitivity test, with no probabilistic claim.
The result concerns local orientation. It leaves sulfur CIP assignment open.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Crystal
open HexagonStrip
noncomputable section

def reported : Fin 4 → V :=
  ![!₂[17202,62246,63136], !₂[19457,75661,63392],
    !₂[13590,57750,49805], !₂[32670,55413,64149]]

def uncertainty : Fin 4 → V :=
  ![!₂[5,5,4], !₂[17,14,14], !₂[20,20,16], !₂[20,19,15]]

def Box (p : Fin 4 → V) : Prop :=
  ∀ i j, |p i j - reported i j| ≤ 3 * uncertainty i j

def volume (p : Fin 4 → V) : ℝ :=
  det (p 1-p 0) (p 2-p 0) (p 3-p 0)

theorem observed : volume reported = -2908698811141 := by
  norm_num [volume,det,reported,Matrix.cons_val_two,Matrix.cons_val_three]

theorem reported_mem : Box reported := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [uncertainty]

/-- Product bounds on nonnegative coordinates. -/
theorem triple {a b c u v w l m n : ℝ}
    (x : l ≤ a ∧ a ≤ u) (y : m ≤ b ∧ b ≤ v) (z : n ≤ c ∧ c ≤ w)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    l*m*n ≤ a*b*c ∧ a*b*c ≤ u*v*w := by
  have ha := hl.trans x.1
  have hb := hm.trans y.1
  have hc := hn.trans z.1
  constructor
  · exact mul_le_mul (mul_le_mul x.1 y.1 hm ha) z.1 hn (mul_nonneg ha hb)
  exact mul_le_mul (mul_le_mul x.2 y.2 hb (ha.trans x.2)) z.2 hc
    (mul_nonneg (ha.trans x.2) (hb.trans y.2))

private theorem robust {a b c : V}
    (x : 2189 ≤ a 0 ∧ a 0 ≤ 2321) (y : 13358 ≤ a 1 ∧ a 1 ≤ 13472)
    (z : 202 ≤ a 2 ∧ a 2 ≤ 310)
    (r : 3537 ≤ -b 0 ∧ -b 0 ≤ 3687) (s : 4421 ≤ -b 1 ∧ -b 1 ≤ 4571)
    (t : 13271 ≤ -b 2 ∧ -b 2 ≤ 13391)
    (u : 15393 ≤ c 0 ∧ c 0 ≤ 15543) (v : 6761 ≤ -c 1 ∧ -c 1 ≤ 6905)
    (w : 956 ≤ c 2 ∧ c 2 ≤ 1070) :
    -3100000000000 < det a b c ∧ det a b c < -2700000000000 := by
  have h₁ := triple x s w (by norm_num) (by norm_num) (by norm_num)
  have h₂ := triple x t v (by norm_num) (by norm_num) (by norm_num)
  have h₃ := triple y t u (by norm_num) (by norm_num) (by norm_num)
  have h₄ := triple y r w (by norm_num) (by norm_num) (by norm_num)
  have h₅ := triple z r v (by norm_num) (by norm_num) (by norm_num)
  have h₆ := triple z s u (by norm_num) (by norm_num) (by norm_num)
  unfold det
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem bounds {p : Fin 4 → V} (h : Box p) :
    -3100000000000 < volume p ∧ volume p < -2700000000000 := by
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

assert_kernel_only observed
assert_kernel_only reported_mem
assert_kernel_only bounds

end
end TetraStereo.Combinatorics.UniversalStereo.Valence.Crystal

import TetraStereo.Combinatorics.UniversalHingeToleranceBiclique

/-!
# Six junctions on two perpendicular arcs

Each triple has a central site and two outer sites. The long cross
spans have squared length R², the short ones R²−h². The smallest
squared distance within either triple is 2Rh−h². For 2h ≤ R this
last value is also a lower bound on the cross spans.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Tolerance
open HexagonStrip
noncomputable section

def arc (R h x : ℝ) : Label → V
  | (false,i) => ![!₂[0,0,0],!₂[x,0,h],!₂[-x,0,h]] i
  | (true,i) => ![!₂[0,0,R],!₂[0,x,R-h],!₂[0,-x,R-h]] i

private theorem coord (a b : V) : ‖a-b‖^2 =
    (a 0-b 0)^2 + (a 1-b 1)^2 + (a ⟨2,by decide⟩-b ⟨2,by decide⟩)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

variable {R h x : ℝ}

theorem arc_cross (hx : x^2 = 2*R*h-2*h^2) (i j : Fin 3) :
    ‖arc R h x (false,i)-arc R h x (true,j)‖^2 =
      if i = 0 ↔ j = 0 then R^2 else R^2-h^2 := by
  rw [coord]
  fin_cases i <;> fin_cases j <;> norm_num [arc] <;> linarith only [hx]

theorem arc_part (hx : x^2 = 2*R*h-2*h^2) (b : Bool) (i j : Fin 3) (ne : i ≠ j) :
    ‖arc R h x (b,i)-arc R h x (b,j)‖^2 =
      if i = 0 ∨ j = 0 then 2*R*h-h^2 else 4*x^2 := by
  rw [coord]
  cases b <;> fin_cases i <;> fin_cases j <;> first
    | exact False.elim (ne rfl)
    | norm_num [arc] ; linarith only [hx]

theorem arc_range (hx : x^2 = 2*R*h-2*h^2) (i j : Fin 3) :
    R^2-h^2 ≤ ‖arc R h x (false,i)-arc R h x (true,j)‖^2 ∧
      ‖arc R h x (false,i)-arc R h x (true,j)‖^2 ≤ R^2 := by
  rw [arc_cross hx]
  split <;> constructor <;> linarith [sq_nonneg h]

theorem arc_pairwise (hx : x^2 = 2*R*h-2*h^2) (pos : 0 < h) (small : 2*h ≤ R) :
    ∀ i j : Label, i ≠ j → 2*R*h-h^2 ≤ ‖arc R h x i-arc R h x j‖^2 := by
  have edge : 2*R*h-h^2 ≤ R^2-h^2 := by
    linarith [mul_le_mul_of_nonneg_right small (show 0 ≤ R by linarith)]
  have inside (b : Bool) (i j : Fin 3) (ne : (b,i) ≠ (b,j)) :
      2*R*h-h^2 ≤ ‖arc R h x (b,i)-arc R h x (b,j)‖^2 := by
    rw [arc_part hx b i j (fun e => ne (e ▸ rfl))]
    split
    · exact le_rfl
    linarith [mul_le_mul_of_nonneg_right small pos.le,sq_nonneg h]
  rintro ⟨b,i⟩ ⟨c,j⟩ ne
  cases b <;> cases c
  · exact inside _ i j ne
  · exact edge.trans (arc_range hx i j).1
  · rw [norm_sub_rev]
    exact edge.trans (arc_range hx j i).1
  exact inside _ i j ne

assert_kernel_only arc_cross
assert_kernel_only arc_part
assert_kernel_only arc_range
assert_kernel_only arc_pairwise
end
end TetraStereo.Combinatorics.Universal.Hinge.Tolerance

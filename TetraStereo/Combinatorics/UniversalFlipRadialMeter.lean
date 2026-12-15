import TetraStereo.Combinatorics.UniversalFlipArcMeter
import TetraStereo.Combinatorics.UniversalFlipRadial

/-!
# Linear arithmetic cost for a ring with one common contact site

Use ordinary lengths for every input. The two linear scans are
independent. This implementation recomputes the upper perimeter in
the second test. Successful existence implies path connectedness.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open Set HexagonCage.Runtime
variable {n : ℕ} (l h d : Fin (n+3) → ℚ)

def radialM : Meter (Option Bool) :=
  (selectM (List.finRange (n+3)) l h).both (arcM h d) fun ok far =>
    ok.map (fun possible => possible && far)

noncomputable def modelQ :=
  screened (fun i => (d i:ℝ)) (Icc (fun i => (l i:ℝ)) (fun i => (h i:ℝ)))

theorem radialM_steps : (radialM l h d).steps = 18*(n+3)+9 := by
  simp only [radialM,Meter.both,selectM_work,arcM_steps]
  omega

theorem radialM_none : (radialM l h d).out = none ↔ ¬ Valid l h := by
  simp [radialM,Meter.both,selectM_none]

theorem radialM_correct (good : Valid l h) :
    (radialM l h d).out = some true ↔ (modelQ l h d).Nonempty := by
  have pos (i) : (0:ℝ) < l i := by exact_mod_cast (good i).1
  have ord (i) : (l i:ℝ) ≤ h i := by exact_mod_cast (good i).2
  rw [modelQ,radial_iff pos ord,← select_iff _ _ pos ord,← selectM_correct l h good,← arcM_iff]
  simp only [radialM,Meter.both]
  cases (selectM (List.finRange (n+3)) l h).out with
  | none => simp
  | some v => cases v <;> simp

theorem radialM_connected (good : Valid l h) :
    (radialM l h d).out = some true ↔ IsPathConnected (modelQ l h d) := by
  have pos (i) : (0:ℝ) < l i := by exact_mod_cast (good i).1
  have ord (i) : (l i:ℝ) ≤ h i := by exact_mod_cast (good i).2
  rw [radialM_correct l h d good,modelQ,radial_connected pos ord,radial_iff pos ord]

theorem radialM_false (good : Valid l h) :
    (radialM l h d).out = some false ↔ modelQ l h d = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty,← radialM_correct l h d good]
  have e : (radialM l h d).out ≠ none := mt (radialM_none _ _ _).mp (not_not.mpr good)
  cases eq : (radialM l h d).out with
  | none => exact (e eq).elim
  | some b => cases b <;> simp

def diameters (j : Fin 14) : ℚ := min j.val (14-j.val) * (77/50:ℚ)

theorem fourteen :
    let h := fun _ : Fin 14 => (77/50:ℚ)
    let run := radialM (n := 11) h h
    (run diameters).out = some true ∧ (run diameters).steps = 261 ∧
    (run (Function.update diameters 7 (107801/10000))).out = some false := by
  decide +kernel

theorem oversize :
    let run := fun x => radialM (n := 1) ![1,1,1,1] ![10,1,1,1] ![0,3,x,1]
    (run 2).out = some true ∧ (run (2001/1000)).out = some false := by
  decide +kernel

assert_kernel_only radialM_steps
assert_kernel_only radialM_none
assert_kernel_only radialM_correct
assert_kernel_only radialM_connected
assert_kernel_only radialM_false
assert_kernel_only fourteen
assert_kernel_only oversize
end TetraStereo.Combinatorics.Universal.Flip.Cone

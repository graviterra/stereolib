import TetraStereo.Combinatorics.UniversalCellEnergy
import TetraStereo.Combinatorics.UniversalEnergyInterval
import TetraStereo.Combinatorics.UniversalPotentialMeterRename

/-!
# One elimination for all real ceilings of a one-coordinate motion

A scalar motion visits the entire closed interval between its endpoints.
Keep the ceiling free and eliminate the possibility of one obstructed
point in that interval. This applies even with strict, disconnected
hard domains, reversed endpoints, and isolated exclusions.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Energy Set HexagonCage.Runtime Work

variable (D : Formula Unit) (p : Expr Unit) (x y : ℚ)

/-- True denotes the intermediate point, false the free ceiling. -/
def intervalBlock : Formula Bool :=
  .and ((Interval.between x y).rename (fun _ => true))
    (.not (.and (D.rename (fun _ => true)) (.le (p.rename (fun _ => true)) (.var false))))

def intervalSpectrum : Formula Unit :=
  (eliminate true (intervalBlock D p x y)).not.rename (fun _ => ())

theorem intervalSpectrum_all (a : ℝ) :
    a ∈ ray (intervalSpectrum D p x y) ↔
      ∀ t ∈ uIcc (x:ℝ) (y:ℝ), D.Holds (fun _ => t) ∧ p.eval (fun _ => t) ≤ a := by
  rw [ray,mem_setOf_eq,intervalSpectrum,Formula.holds_rename,Formula.Holds,eliminate_iff]
  simp [intervalBlock,Formula.holds_rename,Expr.eval_rename,Function.comp_def,
    Interval.between_iff]

theorem intervalSpectrum_iff (a : ℝ) :
    a ∈ ray (intervalSpectrum D p x y) ↔
      JoinedIn (below D (.poly p) a) (realPoint (fun _ => x)) (realPoint (fun _ => y)) := by
  rw [intervalSpectrum_all,Interval.joined_iff]
  constructor
  · intro h z hz
    have e : (fun _ : Unit => z ()) = z := by funext i; cases i; rfl
    obtain ⟨ok,le⟩ := h (z ()) hz
    rw [e] at ok le
    exact ⟨⟨ok,trivial⟩,le⟩
  intro h t ht
  have ht' := h (fun _ => t) ht
  exact ⟨ht'.1.1,ht'.2⟩

theorem intervalSpectrum_eq :
    ray (intervalSpectrum D p x y) =
      ray (spectrum [()] D (.poly p) (fun _ => x) (fun _ => y)) := by
  ext a
  rw [intervalSpectrum_iff,spectrum_iff _ _ _ _ _ (by simp)]

theorem intervalSpectrum_check (a : ℚ) :
    (intervalSpectrum D p x y).check (fun _ => a) = Interval.solve D p a x y := by
  rw [Bool.eq_iff_iff,Formula.check_iff,Interval.solve_iff]
  exact intervalSpectrum_iff D p x y a

def intervalBlockM :=
  let span := renameFM (fun _ => true) (Interval.between x y)
  let hard := renameFM (fun _ => true) D
  let energy := renameEM (fun _ => true) p
  span.both (hard.both energy fun d e => (d.and (.le e (.var false))).not) Formula.and

def intervalSpectrumM :=
  ((intervalBlockM D p x y).next (eliminateM true)).localOp Formula.not
    |>.next (renameFM (fun _ => ()))

def intervalSpectrumCost :=
  let g := intervalBlock D p x y
  formulaNodes (Interval.between x y) + (formulaNodes D + exprNodes p + 1) + 1 +
    stageCost true g + 1 + 1 + formulaNodes (eliminate true g).not + 1

@[simp] theorem intervalSpectrumM_out :
    (intervalSpectrumM D p x y).out = intervalSpectrum D p x y := by
  simp only [intervalSpectrumM,intervalBlockM,Meter.next,Meter.both,Meter.localOp,
    renameFM_out,renameEM_out,eliminateM_out,intervalSpectrum,intervalBlock]

theorem intervalSpectrumM_steps :
    (intervalSpectrumM D p x y).steps = intervalSpectrumCost D p x y := by
  simp only [intervalSpectrumM,intervalBlockM,Meter.next,Meter.both,Meter.localOp,
    renameFM_out,renameEM_out,eliminateM_out,renameFM_steps,renameEM_steps,eliminateM_steps,
    intervalSpectrumCost,intervalBlock]

assert_kernel_only intervalSpectrum_all
assert_kernel_only intervalSpectrum_iff
assert_kernel_only intervalSpectrum_eq
assert_kernel_only intervalSpectrum_check
assert_kernel_only intervalSpectrumM_out
assert_kernel_only intervalSpectrumM_steps

end TetraStereo.Combinatorics.Universal.Cell

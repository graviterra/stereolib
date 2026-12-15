import TetraStereo.Combinatorics.UniversalContactFixed
import TetraStereo.Combinatorics.UniversalContactClamp
import TetraStereo.Combinatorics.UniversalContactCommon
import TetraStereo.Combinatorics.UniversalContactMin

/-!
# A rational decision algorithm with one parity test

Compute the greatest possible common parameter directly. It is
attainable exactly when it is at least the lower bound and the resulting
graph is consistent. Every realizable weak marking works there, with
either bit allowed on a flat tip.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data
open HexagonCage.Runtime Set

variable {J E : Type} (D : Data J E)

def cutM (H : ℚ) (e : E) :=
  clampM H (D.k (D.i e)) (D.k (D.j e)) (D.lo e) (D.hi e)

def commonM : Meter ℚ :=
  (capM D.xs D.L D.k).next fun H => D.minimizeM H (D.cutM H)

def S := D.commonM.out

def solveM [DecidableEq J] : Meter (Option Bool) :=
  let pass := D.commonM.next fun t => (unitOp (decide (D.l ≤ t))).and (D.fixedM t)
  D.guardM.both pass fun good ok => if good then some ok else none

theorem commonM_steps : D.commonM.steps = 3*D.xs.length + 29*D.es.length + 7 := by
  have h (H : ℚ) := D.minimizeM_steps H (D.cutM H)
    (t := 25) (fun _ => rfl)
  simp only [commonM,Meter.next,capM_steps,h]
  ring

theorem solveM_steps [DecidableEq J] :
    D.solveM.steps = 7*D.xs.length + D.es.length*(10*D.xs.length+117) + 19 := by
  simp only [solveM,Meter.both,Meter.and,Meter.next,unitOp,guardM_steps,
    commonM_steps,fixedM_steps]
  ring

theorem common_real :
    (D.S:ℝ) = common (min (D.L:ℝ) D.top) D.K D.es D.i D.j
      (fun e => D.lo e) (fun e => D.hi e) := by
  let H := (capM D.xs D.L D.k).out
  apply eq_of_forall_le_iff
  intro s
  change s ≤ ((D.minimizeM H (D.cutM H)).out:ℝ) ↔ _
  rw [D.le_minimizeM_iff H (D.cutM H),le_common_iff]
  simp only [cutM,clampM_real,H,cap_real,edgeLimit,K]

theorem S_cap : (D.S:ℝ) ≤ min (D.L:ℝ) D.top := by
  rw [D.common_real]
  exact common_cap

theorem S_top : (D.S:ℝ) ≤ D.top := D.S_cap.trans (min_le_right _ _)

variable {D}

theorem joint (h : D.Listed) (v : D.Valid) :
    D.region.Nonempty ↔ D.l ≤ D.S ∧ ∃ b, D.accepts b D.S := by
  rw [← Rat.cast_le (K := ℝ),D.common_real]
  exact common_iff (v.peak h) v.pos v.hK

theorem graph_iff (h : D.Listed) (v : D.Valid) :
    D.region.Nonempty ↔ D.l ≤ D.S ∧
      ∀ x, ¬ ParityWalk D.es D.i D.j (D.flags D.S) x x true := by
  rw [joint h v,obstruction h v D.S_top]

theorem solveM_none [DecidableEq J] (h : D.Listed) :
    D.solveM.out = none ↔ ¬ D.Valid := by
  simp [solveM,Meter.both,guardM_iff h]

theorem solveM_true [DecidableEq J] (h : D.Listed) :
    D.solveM.out = some true ↔ D.Valid ∧ D.region.Nonempty := by
  by_cases v : D.Valid
  · have g := (guardM_iff h).mpr v
    simp only [solveM,Meter.both,Meter.next,Meter.and,unitOp,g,↓reduceIte,Option.some.injEq,
      Bool.and_eq_true,decide_eq_true_eq,and_iff_right v]
    rw [joint h v]
    exact and_congr_right fun _ => fixedM_iff h v D.S_top
  rw [(solveM_none h).mpr v]
  simp [v]

theorem solveM_false [DecidableEq J] (h : D.Listed) :
    D.solveM.out = some false ↔ D.Valid ∧ D.region = ∅ := by
  have yes := solveM_true h
  have bad := solveM_none h
  rw [← Set.not_nonempty_iff_eq_empty]
  cases e : D.solveM.out with
  | none => grind
  | some x => cases x <;> grind

assert_kernel_only commonM_steps
assert_kernel_only common_real
assert_kernel_only graph_iff
assert_kernel_only solveM_none
assert_kernel_only solveM_true
assert_kernel_only solveM_false
assert_kernel_only solveM_steps
end TetraStereo.Combinatorics.Universal.Flip.Fan.Data

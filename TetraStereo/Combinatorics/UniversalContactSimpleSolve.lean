import TetraStereo.Combinatorics.UniversalContactOne
import TetraStereo.Combinatorics.UniversalContactPred
import TetraStereo.Combinatorics.UniversalContactStrict

/-!
# Deciding compiled feasibility without a separation promise

The scan computes a common strict predecessor eagerly. It is used
only when S violates the strict inequality for a tied pair. Even
with repeated parameters there is just one call to parity elimination.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data
open HexagonCage.Runtime UniversalStereo Set

variable {J E : Type} [DecidableEq J] (D : Data J E)

def chooseM (s : ℚ) :=
  (D.strictM s).both (D.predM s) fun clear r => if clear then s else r

def simpleM : Meter (Option Bool) :=
  let answer := D.commonM.next fun s =>
    (D.chooseM s).next fun t =>
    D.pairsM.next fun pairs => D.trialM pairs s t
  D.guardM.both answer fun ok yes => if ok then some yes else none

def simpleCost (n m : ℕ) := 10*n^3 + 57*n^2 + 11*n + m*(10*n+153) + 29

theorem simpleM_steps : D.simpleM.steps = simpleCost D.xs.length D.es.length := by
  simp only [simpleM,chooseM,Meter.next,Meter.both,guardM_steps,commonM_steps,
    strictM_steps,predM_steps,pairsM_steps,trialM_steps,trialCost,simpleCost]
  ring

assert_kernel_only simpleM_steps


omit [DecidableEq J] in
theorem predecessor : D.Earlier (D.predM D.S).out :=
  ⟨D.predM_lt,fun _ lt ac => D.predM_ge D.S_cap lt ac⟩

variable {D}

theorem chooseM_iff (h : D.Listed) (v : D.Valid) :
    (D.trialM D.pairsM.out D.S (D.chooseM D.S).out).out = true ↔
      ∃ p ∈ D.region, Function.Injective p := by
  apply one_iff h v D.predecessor
  have spec : (D.strictM D.S).out = true ↔ D.Clear D.S := strictM_iff h _
  simp only [chooseM,Meter.both]
  exact ⟨fun yes => if_pos (spec.mpr yes),fun no => if_neg (mt spec.mp no)⟩

theorem simpleM_none (h : D.Listed) : D.simpleM.out = none ↔ ¬ D.Valid := by
  simp [simpleM,Meter.both,guardM_iff h]

theorem simpleM_true (h : D.Listed) :
    D.simpleM.out = some true ↔ D.Valid ∧ ∃ p ∈ D.region, Function.Injective p := by
  by_cases v : D.Valid
  · have g := (guardM_iff h).mpr v
    simp only [simpleM,Meter.both,Meter.next,g,↓reduceIte,Option.some.injEq,and_iff_right v]
    exact chooseM_iff h v
  rw [(simpleM_none h).mpr v]
  simp [v]

theorem simpleM_compile (h : D.Listed) (v : D.Valid) :
    D.simpleM.out = some true ↔ (compile D.atoms D.constraints).Sat := by
  rw [simpleM_true h,and_iff_right v,constraints_sat h]

theorem simpleM_reject (h : D.Listed) (v : D.Valid) :
    D.simpleM.out = some false ↔ ¬ (compile D.atoms D.constraints).Sat := by
  rw [← simpleM_compile h v]
  have ok := mt (simpleM_none h).mp (not_not.mpr v)
  cases e : D.simpleM.out with
  | none => exact (ok e).elim
  | some b => cases b <;> simp

assert_kernel_only predecessor
assert_kernel_only chooseM_iff
assert_kernel_only simpleM_none
assert_kernel_only simpleM_true
assert_kernel_only simpleM_compile
assert_kernel_only simpleM_reject

end TetraStereo.Combinatorics.Universal.Flip.Fan.Data

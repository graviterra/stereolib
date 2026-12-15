import TetraStereo.Combinatorics.UniversalPivotMeter
import TetraStereo.Combinatorics.UniversalMeterRows

/-!
# Complete arithmetic work recurrence for the general decision procedure

The recurrence is instance-sensitive. Each variable pays for its own
row expansion and every resulting conjunction. The final rational
evaluation pays for every visited node of the projected syntax.
-/
namespace TetraStereo.Combinatorics.Universal.Work
open HexagonCage.Runtime
variable {α : Type} [DecidableEq α]

def eliminateM (i : α) (f : Formula α) :=
  (rowsM i f true).next (foldM .bot Formula.or pivotM)

@[simp] theorem eliminateM_out (i : α) (f : Formula α) :
    (eliminateM i f).out = eliminate i f := by
  simp [eliminateM,Meter.next,foldM_out,eliminate,Formula.any]

def stageCost (i : α) (f : Formula α) :=
  (rowsM i f true).steps + cells (rows i f true) (fun ps => (pivotM ps).steps) + 1

theorem eliminateM_steps (i : α) (f : Formula α) :
    (eliminateM i f).steps = stageCost i f := by
  simp [stageCost,eliminateM,Meter.next,foldM_steps]

def projectM : List α → Formula α → Meter (Formula α)
  | [], f => unitOp f
  | i::xs, f => (projectM xs f).next (eliminateM i)

@[simp] theorem projectM_out (xs : List α) (f : Formula α) :
    (projectM xs f).out = project xs f := by
  induction xs <;> simp_all [projectM,Meter.next,project,unitOp]

def stages : List α → Formula α → ℕ
  | [], _ => 1
  | i::xs, f => stages xs f + stageCost i (project xs f) + 1

theorem projectM_steps (xs : List α) (f : Formula α) :
    (projectM xs f).steps = stages xs f := by
  induction xs <;> simp_all [projectM,stages,Meter.next,eliminateM_steps,unitOp]

def decideSatM (xs : List α) (f : Formula α) : Meter Bool :=
  (projectM xs f).next (checkM (fun _ => 0))

@[simp] theorem decideSatM_out (xs : List α) (f : Formula α) :
    (decideSatM xs f).out = decideSat xs f := by
  simp [decideSatM,decideSat,Meter.next]

def work (xs : List α) (f : Formula α) :=
  stages xs f + formulaNodes (project xs f) + 1

theorem decideSatM_steps (xs : List α) (f : Formula α) :
    (decideSatM xs f).steps = work xs f := by
  simp [decideSatM,work,Meter.next,projectM_steps,checkM_steps]

theorem decideSatM_spec (xs : List α) (f : Formula α) (full : ∀ i, i ∈ xs) :
    ((decideSatM xs f).out = true ↔ f.Sat) ∧ (decideSatM xs f).steps = work xs f :=
  ⟨by rw [decideSatM_out,decideSat_iff xs f full],decideSatM_steps xs f⟩

assert_kernel_only decideSatM_spec
end TetraStereo.Combinatorics.Universal.Work

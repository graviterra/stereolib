import TetraStereo.Combinatorics.UniversalRingNetworkSensorQueryCore

/-!
# Simultaneous geometric loss and observational survival

A sensor assigns one polynomial predicate to each ordered site pair.
Use a constant predicate outside the observed slots. The list of broken
geometric permutations and the list of retained observation permutations
are independent. Neither test assumes local constancy of any reading.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery
open Equiv Set HexagonStrip Universal UniversalStereo Universal.Choice.Orbit
open Universal.Energy.Scale Recover

variable {I : Type}

abbrev Sensor (I : Type) := I × I → Formula (I × I)

def records (s : Sensor I) (E : Table I) (ij : I × I) := (s ij).Holds E

def keeps (s : Sensor I) (E : Table I) (g : Perm I) :=
  ∀ i j, records s E (g i,g j) ↔ records s E (i,j)

/-- Uniform strict threshold on squared distances, with equality classified as far. -/
def contact (t : ℚ) : Sensor I := fun ij => .lt (.var ij) (.rat t)

theorem keeps_contact (t : ℚ) (E : Table I) (g : Perm I) :
    keeps (contact t) E g ↔ ∀ i j, E (g i,g j) < (t : ℝ) ↔ E (i,j) < (t : ℝ) := by
  simp only [keeps, records, contact, Formula.Holds, Expr.eval]

variable (atoms : List I) (bond : I → I → Prop) (extra : Formula (I × I))
  (s : Sensor I) (kill keep : List (Perm I))

/-- Both permutation lists are tested on the same table of one injective
placement in three dimensions. The extra guard can constrain angles etc. -/
def window (bond : I → I → Prop) (D : Table I) (extra : Formula (I × I))
    (s : Sensor I) (kill keep : List (Perm I)) : Set (Table I) :=
  {E | (∃ q : I → V, Function.Injective q ∧ table q = E) ∧
    (∀ i j, bond i j → E (i,j) = D (i,j)) ∧ extra.Holds E ∧
    (∀ g ∈ kill, ¬ Preserved E g) ∧ ∀ g ∈ keep, keeps s E g}

def geometricF (g : Perm I) : Formula (I × I) :=
  .all atoms fun i => .all atoms fun j => .eq (.var (g i,g j)) (.var (i,j))

def sensorF (g : Perm I) : Formula (I × I) :=
  .all atoms fun i => .all atoms fun j =>
    .and ((s (g i,g j)).imp (s (i,j))) ((s (i,j)).imp (s (g i,g j)))

def conditions : Formula (I × I) :=
  extra.and (.and (.all kill (fun g => (geometricF atoms g).not)) (.all keep (sensorF atoms s)))

theorem geometricF_iff (full : ∀ i, i ∈ atoms) (g : Perm I) (E : Table I) :
    (geometricF atoms g).Holds E ↔ Preserved E g := by
  simp [geometricF,Preserved,full]

theorem sensorF_iff (full : ∀ i, i ∈ atoms) (g : Perm I) (E : Table I) :
    (sensorF atoms s g).Holds E ↔ keeps s E g := by
  simp only [sensorF, keeps, records, Formula.holds_all, full, true_implies,
    Formula.Holds, Formula.holds_imp, iff_iff_implies_and_implies]

theorem feasible_eq (full : ∀ i, i ∈ atoms) (D : Table I) :
    feasible bond D (conditions atoms extra s kill keep) = window bond D extra s kill keep := by
  ext E
  simp only [feasible, window, mem_setOf_eq, conditions, Formula.Holds,
    Formula.holds_all, geometricF_iff atoms full, sensorF_iff atoms s full]

variable [DecidableEq I] [DecidableRel bond]

def check (D : I × I → ℚ) : Bool :=
  (existsF atoms bond (conditions atoms extra s kill keep)).check D

def germCheck (D : I × I → ℚ) : Bool :=
  (arbitrarilyF atoms bond (conditions atoms extra s kill keep)).check D

/-- A global witness, with the bond values of D but no centre-cell restriction. -/
theorem check_iff (full : ∀ i, i ∈ atoms) (D : I × I → ℚ) :
    check atoms bond extra s kill keep D = true ↔
      (window bond (fun ij => (D ij : ℝ)) extra s kill keep).Nonempty := by
  rw [check,Formula.check_iff,existsF_iff atoms bond _ full,feasible_eq atoms bond _ _ _ _ full]

/-- A witness in every positive-radius ball, with locks still relative
to the original D. To force a genuine loss at D, include at least one
permutation preserving D in the kill list. -/
theorem germCheck_iff [Fintype I] (full : ∀ i, i ∈ atoms) (D : I × I → ℚ) :
    germCheck atoms bond extra s kill keep D = true ↔
      (fun ij => (D ij : ℝ)) ∈ closure (window bond (fun ij => (D ij : ℝ)) extra s kill keep) := by
  rw [germCheck,Formula.check_iff,arbitrarilyF_iff atoms bond _ full,
    feasible_eq atoms bond _ _ _ _ full]

assert_kernel_only keeps_contact
assert_kernel_only geometricF_iff
assert_kernel_only sensorF_iff
assert_kernel_only feasible_eq
assert_kernel_only check_iff
assert_kernel_only germCheck_iff
end TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery

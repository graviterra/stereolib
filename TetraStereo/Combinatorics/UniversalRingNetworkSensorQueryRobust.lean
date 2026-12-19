import TetraStereo.Combinatorics.UniversalRingNetworkSensorQuery
import TetraStereo.Combinatorics.UniversalRingNetworkSensorOrbit

/-!
# Decide robust survival of a bank of threshold observations

One actual table must realize all constraints and break every listed
geometric symmetry. Every error vector within the specified box must
preserve every required symmetry, simultaneously at every threshold.
A reading has one shared error across uses. Errors are in squared
distance units and are independent across distinct ordered pairs.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery
open Equiv Set HexagonStrip Universal UniversalStereo Universal.Choice.Orbit
open Universal.Energy.Scale Recover

variable {I : Type}
open SensorOrbit

variable (atoms : List I) (bond : I → I → Prop) (extra : Formula (I × I))
  (kill keep : List (Perm I)) (bank : List ℚ) (r : ℚ)

def safe (E : Table I) :=
  ∀ F, Within E F (r : ℝ) → ∀ t ∈ bank, ∀ g ∈ keep, g ∈ mask (cut F (t : ℝ))

def robustWindow (bond : I → I → Prop) (D : Table I) (extra : Formula (I × I))
    (kill keep : List (Perm I)) (bank : List ℚ) (r : ℚ) : Set (Table I) :=
  {E | (∃ p : I → V, Function.Injective p ∧ table p = E) ∧
    (∀ i j, bond i j → E (i,j) = D (i,j)) ∧ extra.Holds E ∧
    (∀ g ∈ kill, ¬ Preserved E g) ∧ safe keep bank r E}

variable [DecidableEq I]

private def safePairF (t : ℚ) (x y : I × I) : Formula (I × I) :=
  if x = y then .top else
    .or (.and (.le (.rat (t+r)) (.var x)) (.le (.rat (t+r)) (.var y)))
        (.and (.lt (.var x) (.rat (t-r))) (.lt (.var y) (.rat (t-r))))

private theorem safePairF_iff (hr : 0 ≤ r) (t : ℚ) (x y : I × I) (E : Table I) :
    (safePairF r t x y).Holds E ↔
      ∀ F, Within E F (r : ℝ) → (F x < (t : ℝ) ↔ F y < (t : ℝ)) := by
  rw [pair_iff (by exact_mod_cast hr : (0 : ℝ) ≤ r)]
  unfold safePairF
  by_cases eq : x = y
  · simp [eq]
  simp only [if_false, Formula.Holds, Expr.eval, Rat.cast_add, Rat.cast_sub,
    eq, false_or, danger, mem_Ioc, not_and_or, not_lt, not_le,
    le_sub_iff_add_le, le_min_iff, ← lt_sub_iff_add_lt, max_lt_iff]

def safeF : Formula (I × I) :=
  .all bank fun t => .all keep fun g =>
    .all (atoms.product atoms) fun x => safePairF r t x (move g x)

theorem safeF_iff (full : ∀ i, i ∈ atoms) (hr : 0 ≤ r) (E : Table I) :
    (safeF atoms keep bank r).Holds E ↔ safe keep bank r E := by
  have p : ∀ x, x ∈ atoms.product atoms :=
    fun _ => List.mem_product.mpr ⟨full _,full _⟩
  simp only [safeF, Formula.holds_all, p, true_implies, safePairF_iff r hr]
  exact ⟨fun h F a t b g c => cut_iff.mpr fun x => h t b g c x F a,
    fun h t b g c x F a => cut_iff.mp (h F a t b g c) x⟩

def goalF : Formula (I × I) :=
  extra.and (.and (.all kill (fun g => (geometricF atoms g).not))
    (safeF atoms keep bank r))

theorem goalF_eq (full : ∀ i, i ∈ atoms) (hr : 0 ≤ r) (D : Table I) :
    feasible bond D (goalF atoms extra kill keep bank r) =
      robustWindow bond D extra kill keep bank r := by
  ext E
  simp only [feasible, robustWindow, mem_setOf_eq, goalF, Formula.Holds,
    Formula.holds_all, geometricF_iff atoms full, safeF_iff atoms keep bank r full hr]

variable [DecidableRel bond]

def robustCheck (D : I × I → ℚ) : Bool :=
  (existsF atoms bond (goalF atoms extra kill keep bank r)).check D

def robustGerm (D : I × I → ℚ) : Bool :=
  (arbitrarilyF atoms bond (goalF atoms extra kill keep bank r)).check D

theorem robustCheck_iff (full : ∀ i, i ∈ atoms) (hr : 0 ≤ r) (D : I × I → ℚ) :
    robustCheck atoms bond extra kill keep bank r D = true ↔
      (robustWindow bond (fun ij => (D ij : ℝ)) extra kill keep bank r).Nonempty := by
  rw [robustCheck,Formula.check_iff,existsF_iff atoms bond _ full,
    goalF_eq atoms bond _ _ _ _ r full hr]

theorem robustGerm_iff [Fintype I] (full : ∀ i, i ∈ atoms) (hr : 0 ≤ r)
    (D : I × I → ℚ) :
    robustGerm atoms bond extra kill keep bank r D = true ↔
      (fun ij => (D ij : ℝ)) ∈ closure
        (robustWindow bond (fun ij => (D ij : ℝ)) extra kill keep bank r) := by
  rw [robustGerm,Formula.check_iff,arbitrarilyF_iff atoms bond _ full,
    goalF_eq atoms bond _ _ _ _ r full hr]

assert_kernel_only safeF_iff
assert_kernel_only goalF_eq
assert_kernel_only robustCheck_iff
assert_kernel_only robustGerm_iff
end TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery

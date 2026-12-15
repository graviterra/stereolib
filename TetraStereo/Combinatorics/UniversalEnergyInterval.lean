import TetraStereo.Combinatorics.UniversalEnergyFence
import Mathlib.Analysis.Convex.PathConnected

/-!
# Exact one-coordinate motion without a search over paths

A real path must meet each intermediate scalar value. Conversely, if
the entire closed interval is admissible, the straight segment works.
A single real variable therefore suffices to look for an obstruction,
even with strict domain conditions and disconnected feasible sets.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.Interval
open Set HexagonCage.Runtime

theorem joined_iff (K : Set (Unit → ℝ)) (x y : Unit → ℝ) :
    JoinedIn K x y ↔ ∀ z : Unit → ℝ, z () ∈ uIcc (x ()) (y ()) → z ∈ K := by
  constructor
  · rintro ⟨γ,hγ⟩ z hz
    have hs : x ∈ range γ := ⟨0,γ.source⟩
    have ht : y ∈ range γ := ⟨1,γ.target⟩
    have hc := isPreconnected_range γ.continuous
    have hv : ∃ w ∈ range γ, w () = z () := by
      rcases mem_uIcc.mp hz with h|h
      · exact hc.intermediate_value hs ht (continuous_apply ()).continuousOn h
      exact hc.intermediate_value ht hs (continuous_apply ()).continuousOn h
    obtain ⟨_,⟨t,rfl⟩,e⟩ := hv
    have eq : γ t = z := funext fun _ => e
    exact eq ▸ hγ t
  intro all
  apply JoinedIn.of_segment_subset
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  apply all
  rw [← segment_eq_uIcc]
  exact ⟨a,b,ha,hb,hab,rfl⟩

variable (D : Formula Unit) (p : Expr Unit) (a x y : ℚ)

def z : Expr Unit := .var ()

/-- A closed interval in either direction, including coincident endpoints. -/
def between : Formula Unit := .le ((z - .rat x) * (z - .rat y)) 0

theorem between_iff (v : Unit → ℝ) :
    (between x y).Holds v ↔ v () ∈ uIcc (x:ℝ) (y:ℝ) := by
  simp only [between,z,Formula.Holds,Expr.eval,Nat.cast_zero,Rat.cast_zero,
    mul_nonpos_iff,sub_nonneg,sub_nonpos,mem_uIcc]
  tauto

def obstruction : Formula Unit := .and (between x y) (.not (.and D (.le p (.rat a))))

def solve := !decideSat [()] (obstruction D p a x y)

theorem solve_iff :
    solve D p a x y = true ↔
      JoinedIn (below D (.poly p) a) (realPoint (fun _ => x)) (realPoint (fun _ => y)) := by
  rw [solve,Bool.not_eq_true',reject_iff [()] _ (by simp),joined_iff]
  have no_failure (A B : Prop) : (¬ (A ∧ ¬ B)) ↔ (A → B) := by tauto
  simp only [obstruction,Formula.Holds,between_iff,Expr.eval,no_failure,
    realPoint,below,region,allowed,Potential.val,Potential.Defined,mem_setOf_eq,and_true]

/-- The fixed-size wrapper passes the supplied formula and energy by
reference. Subsequent expansion and evaluation pay their full costs. -/
def solveM : Meter Bool :=
  ((unitOp (obstruction D p a x y)).next (Work.decideSatM [()])).localOp Bool.not

def cost := 1 + Work.work [()] (obstruction D p a x y) + 1 + 1

@[simp] theorem solveM_out : (solveM D p a x y).out = solve D p a x y := by
  simp only [solveM,Meter.localOp,Meter.next,unitOp,Work.decideSatM_out,solve]

theorem solveM_steps : (solveM D p a x y).steps = cost D p a x y := by
  simp only [solveM,Meter.localOp,Meter.next,unitOp,Work.decideSatM_steps,cost]

theorem solveM_spec :
    ((solveM D p a x y).out = true ↔
      JoinedIn (below D (.poly p) a) (realPoint (fun _ => x)) (realPoint (fun _ => y))) ∧
    (solveM D p a x y).steps = cost D p a x y :=
  ⟨by rw [solveM_out,solve_iff],solveM_steps _ _ _ _ _⟩

assert_kernel_only joined_iff
assert_kernel_only solve_iff
assert_kernel_only solveM_out
assert_kernel_only solveM_steps
assert_kernel_only solveM_spec

/-- A symbolic check covering every rational level of the double well.
The two minima have energy zero and the separating maximum has energy one. -/
theorem doubleWell_iff :
    solve .top ((z*z-1)*(z*z-1)) a (-1) 1 = true ↔ 1 ≤ a := by
  rw [solve_iff,joined_iff]
  constructor
  · intro h
    have m := (h (fun _ => 0) (by norm_num [realPoint,mem_uIcc])).2
    norm_num [Potential.val,z] at m
    exact_mod_cast m
  intro ha v hv
  refine ⟨⟨trivial,trivial⟩,?_⟩
  rw [uIcc_of_le (by norm_num [realPoint])] at hv
  have hs : -1 ≤ v () ∧ v () ≤ 1 := by simpa [realPoint] using hv
  have ht : v () * v () ≤ 1 := by nlinarith [hs.1,hs.2]
  have h₁ : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have h₂ : 0 ≤ v () * v () * (1 - v () * v ()) :=
    mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr ht)
  norm_num [Potential.val,z]
  nlinarith [mul_self_nonneg (v ())]

assert_kernel_only doubleWell_iff

-- The ceiling is met tangentially at zero. A lower ceiling fails.
#guard solve .top (1 - z*z) 1 (-1) 1
#guard !solve .top (1 - z*z) (99/100) 1 (-1)
-- A double root at an excluded point splits the interval.
#guard !solve (.not (.eq (z*z) 0)) 0 0 (-1) 1
#guard solve (.not (.eq (z*z) 0)) 0 0 1 2
-- An isolated, irrational forbidden point cannot be found by a rational mesh.
#guard !solve (.not (.eq ((z*z-2)*(z*z-2)) 0)) 0 0 1 2
#guard solve (.not (.eq ((z*z-2)*(z*z-2)) 0)) 0 0 0 1
-- A double well at the barrier threshold and just below it.
#guard solve .top ((z*z-1)*(z*z-1)) 1 (-1) 1
#guard !solve .top ((z*z-1)*(z*z-1)) (999/1000) (-1) 1
-- Coincident endpoints still have to be feasible.
#guard !solve .top (z*z) 0 1 1
#guard solve .top (z*z) 0 0 0

end TetraStereo.Combinatorics.Universal.Energy.Interval

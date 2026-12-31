import TetraStereo.Engine.RingDiolCrystal

/-!
# The cost of leaving two hydrogen directions unrestricted

In the length-only model of the 24-site diol, reflect H1A through C1 and
H2A through C2 independently. The two ordered ligand readings can take all
four pairs with the same heavy coordinates, bond lengths and E report.
These are mathematical test inputs. Every reflected C–H bond makes an acute
angle with the corresponding C–O bond, unlike the deposited model.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingDiolHydrogen

open OneCenter RingAlkeneAuxiliary RingDiolCrystal
open RingAlkenePlanarity (placement scalar)
open RingAlkeneReportSign (point)
open TetraStereo.Combinatorics.Universal TetraStereo.Combinatorics.UniversalStereo
open TetraStereo.Combinatorics.UniversalCarbon
open scoped InnerProductSpace

/-- The two replacement sites have fractional coordinates 2 C1 − H1A
and 2 C2 − H2A in the units of the original model. -/
def toggle (a b : RS) : SpatialConfiguration :=
  let ps := if a = .S then original.positions.set 12 (xyz 69232 63082 7674)
            else original.positions
  ⟨if b = .S then ps.set 13 (xyz 58630 70084 16026) else ps⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem unchanged (a b : RS) :
    (toggle a b).positions.length = 24 ∧ (toggle a b).positions.Nodup ∧
    ∀ i : Fin 24, i.val ≠ 12 → i.val ≠ 13 →
      (toggle a b).positions[i.val]? = original.positions[i.val]? := by
  cases a <;> cases b <;> decide +kernel

theorem reports (a b : RS) :
    fromRaw? diol (toggle a b) 4 5 = some ranked ∧
    hands (toggle a b) = (some a, some b) := by
  constructor
  · apply read_face
    · exact (unchanged a b).1
    cases a <;> cases b <;> decide +kernel
  cases a <;> cases b <;> decide +kernel

noncomputable def pos (s : SpatialConfiguration) := placement (point s)

/-- The rational dot product of the two rays from c to i and j. -/
def bend (s : SpatialConfiguration) (c i j : Nat) :=
  (innerExpr (minus (position i) (position c)) (minus (position j) (position c))).evalQ
    (scalar (point s))

theorem bend_cast (s : SpatialConfiguration) (c i j : Nat) :
    (bend s c i j : ℝ) = ⟪pos s i - pos s c, pos s j - pos s c⟫_ℝ := by
  rw [bend, Expr.evalQ_cast, eval_innerExpr, realize_minus, realize_minus]
  rfl

theorem fixed_lengths (a b : RS) :
    ∀ e ∈ diol.bonds, ‖pos (toggle a b) e.source - pos (toggle a b) e.target‖ =
      ‖pos original e.source - pos original e.target‖ := by
  have all : diol.bonds.all (fun e => decide
      (bend (toggle a b) e.target e.source e.source =
       bend original e.target e.source e.source)) = true := by
    cases a <;> cases b <;> decide +kernel
  intro e he
  have ok := of_decide_eq_true (List.all_eq_true.mp all e he)
  have eq := congrArg (fun z : ℚ => (z : ℝ)) ok
  simp only [bend_cast, real_inner_self_eq_norm_sq] at eq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq

/-- Each H–C–O angle is obtuse in the original and acute exactly when
the corresponding H was reversed. This diagnosis concerns these four
inputs only. -/
theorem angle_signs (a b : RS) :
    (bend (toggle a b) 0 12 8 < 0 ↔ a = .R) ∧
    (0 < bend (toggle a b) 0 12 8 ↔ a = .S) ∧
    (bend (toggle a b) 1 13 9 < 0 ↔ b = .R) ∧
    (0 < bend (toggle a b) 1 13 9 ↔ b = .S) := by
  cases a <;> cases b <;> decide +kernel

assert_kernel_only unchanged
assert_kernel_only reports
assert_kernel_only bend_cast
assert_kernel_only fixed_lengths
assert_kernel_only angle_signs

end TetraStereo.Engine.RingDiolHydrogen

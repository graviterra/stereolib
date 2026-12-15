import TetraStereo.Combinatorics.UniversalCellHingeFrontier
import TetraStereo.Combinatorics.UniversalCellEnergy

/-!
# All three symbolic path outcomes for the same ring and energy

The formulas differ only in the contact rule and the freedom to move
the obstacle. The equality at energy four is included with contact,
excluded by strict sliding, and no ceiling works with strict pinning.
-/

namespace TetraStereo.Combinatorics.Universal.Cell.Obstacle

open Energy Set

inductive Mode where
  | contact
  | pinned
  | sliding
  deriving DecidableEq, Repr

def rule : Mode → Hinge.State → ℝ → Prop
  | .contact => fun p d => d = 0 ∧ 1 ≤ gap p d
  | .pinned => fun p d => d = 0 ∧ 1 < gap p d
  | .sliding => fun p d => 1 < gap p d

def y : Expr Axis := .var (some false)
def z : Expr Axis := .var (some true)
def d : Expr Axis := .var none

def energy : Potential Axis :=
  let w := 5*y + 3
  .poly (w*w + d*d)

def gapExpr : Expr Axis :=
  let w := 2+y+d
  w*w + z*z

def ruleF : Mode → Formula Axis
  | .contact => .and (.eq d 0) (.le 1 gapExpr)
  | .pinned => .and (.eq d 0) (.lt 1 gapExpr)
  | .sliding => .lt 1 gapExpr

def domain (m : Mode) : Formula Axis :=
  .and (Hinge.hard.rename some) (.and (.le 0 d) (ruleF m))

theorem gapExpr_eval (q : Config) : gapExpr.eval q = gap (project q) (shift q) := by
  norm_num [gap_eq,gapExpr,y,z,d,shift,project,sq]

theorem energy_eval (q : Config) :
    energy.val q = Hinge.strain.val (project q) + shift q ^ 2 := by
  norm_num [energy,Potential.val,Hinge.strain_eval,project,shift,d,y,sq]

theorem ruleF_iff (m : Mode) (q : Config) :
    (ruleF m).Holds q ↔ rule m (project q) (shift q) := by
  cases m <;> norm_num [ruleF,rule,shift,d,gapExpr_eval]

theorem level_eq (m : Mode) (a : ℝ) :
    below (domain m) energy a = space (rule m) a := by
  ext q
  have hr : Hinge.hard.Holds (q ∘ some) ↔ project q ∈ region Hinge.hard Hinge.strain :=
    ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
  have he : energy.Defined q := trivial
  simp only [below,allowed,region,domain,mem_setOf_eq,Formula.Holds,Formula.holds_rename,
    ruleF_iff,hr,he,energy_eval,space,and_assoc]
  norm_num [shift,d,region,allowed,Hinge.strain,Potential.Defined]

def accepted (m : Mode) := ceilings (domain m) energy (realPoint start) (realPoint finish)
noncomputable def infimum (m : Mode) :=
  barrier (domain m) energy (realPoint start) (realPoint finish)

def symbolic (m : Mode) := spectrum vars (domain m) energy start finish

theorem accepted_iff (m : Mode) (a : ℝ) : a ∈ accepted m ↔ Motion (rule m) a := by
  rw [accepted,ceilings,mem_setOf_eq,level_eq,Motion]

theorem accepted_contact : accepted .contact = Ici 4 :=
  Set.ext fun a => (accepted_iff .contact a).trans pinned_contact

theorem accepted_pinned : accepted .pinned = ∅ :=
  Set.eq_empty_of_forall_notMem fun a h => pinned_strict ((accepted_iff .pinned a).mp h)

theorem accepted_sliding : accepted .sliding = Ioi 4 :=
  Set.ext fun a => (accepted_iff .sliding a).trans sliding_strict

theorem infimum_contact : infimum .contact = 4 := by
  change sInf (accepted .contact) = 4
  rw [accepted_contact,csInf_Ici]

theorem infimum_sliding : infimum .sliding = 4 := by
  change sInf (accepted .sliding) = 4
  rw [accepted_sliding,csInf_Ioi]

theorem cases_at (m : Mode) :
    (classify (symbolic m) = .unreachable ↔ accepted m = ∅) ∧
    (classify (symbolic m) = .attained ↔ accepted m = Ici (infimum m)) ∧
    (classify (symbolic m) = .unattained ↔ accepted m = Ioi (infimum m)) ∧
    (∀ a, a ∈ ray (boundary (symbolic m)) ↔ (accepted m).Nonempty ∧ a = infimum m) :=
  spectrum_cases vars (domain m) energy start finish full

theorem trichotomy :
    classify (symbolic .contact) = .attained ∧
    classify (symbolic .pinned) = .unreachable ∧
    classify (symbolic .sliding) = .unattained :=
  ⟨(cases_at .contact).2.1.mpr (by rw [infimum_contact,accepted_contact]),
   (cases_at .pinned).1.mpr accepted_pinned,
   (cases_at .sliding).2.2.1.mpr (by rw [infimum_sliding,accepted_sliding])⟩

/-- A direct comparison for this model. The large generic formula need
not be evaluated during the replays. -/
def test : Mode → ℚ → Bool
  | .contact,a => decide (4 ≤ a)
  | .pinned,_ => false
  | .sliding,a => decide (4 < a)

theorem test_eq (m : Mode) (a : ℚ) :
    test m a = pathTest vars (domain m) energy start finish a := by
  rw [Bool.eq_iff_iff,pathTest_iff _ _ _ _ _ full]
  change test m a = true ↔ (a:ℝ) ∈ accepted m
  cases m with
  | contact =>
    rw [test,decide_eq_true_eq,accepted_contact,mem_Ici]
    norm_cast
  | pinned => simp [test,accepted_pinned]
  | sliding =>
    rw [test,decide_eq_true_eq,accepted_sliding,mem_Ioi]
    norm_cast

assert_kernel_only gapExpr_eval
assert_kernel_only energy_eval
assert_kernel_only level_eq
assert_kernel_only accepted_contact
assert_kernel_only accepted_pinned
assert_kernel_only accepted_sliding
assert_kernel_only infimum_contact
assert_kernel_only infimum_sliding
assert_kernel_only trichotomy
assert_kernel_only test_eq

#guard test .contact 4
#guard !test .pinned 4
#guard !test .pinned 1000000
#guard !test .sliding 4
#guard test .sliding (4 + 1/1000000)
#guard !test .contact (4 - 1/1000000)

end TetraStereo.Combinatorics.Universal.Cell.Obstacle

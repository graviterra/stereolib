import TetraStereo.Combinatorics.UniversalCellBool
import TetraStereo.Combinatorics.UniversalCellMotionReplay
import TetraStereo.Combinatorics.UniversalCellRings

/-!
# Direct fixed-ceiling evaluation for ring systems

If the cover has just one label, skip the edge tests. Otherwise
evaluate each edge and endpoint before propagating. The expanded
Boolean formula need never be traversed by this evaluator.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open HexagonCage.Runtime Work Energy UniversalStereo

section
variable {α β : Type} [DecidableEq α] [DecidableEq β] (xs : List α)
  (x y : α → Expr β) (r : β) (b : β → ℚ)

def routeM (cs : List (Formula (α ⊕ β))) :=
  (unitOp cs).next fun
    | [c] => ((endpointFM x r c).both (endpointFM y r c) Formula.and).next (checkM b)
    | ds => connectCheckM xs ds x y r b

def routeCost (cs : List (Formula (α ⊕ β))) :=
  let body := match cs with
    | [c] => endpointCost x c + endpointCost y c + 1 +
      formulaNodes ((endpointF x r c).and (endpointF y r c)) + 1
    | ds => connectCheckCost xs ds x y r
  1 + body + 1

@[simp] theorem routeM_out (cs : List (Formula (α ⊕ β))) :
    (routeM xs x y r b cs).out = (connect xs cs x y r).check b := by
  match cs with
  | [] => exact connectCheckM_out xs [] x y r b
  | c::d::cs => exact connectCheckM_out xs (c::d::cs) x y r b
  | [c] =>
    rw [routeM,Meter.next,unitOp]
    simp only [Meter.next,checkM_out]
    rw [Bool.eq_iff_iff,Formula.check_iff,Formula.check_iff]
    exact MotionReplay.shortcut_iff r xs x y [c] _

theorem routeM_steps (cs : List (Formula (α ⊕ β))) :
    (routeM xs x y r b cs).steps = routeCost xs x y r cs := by
  match cs with
  | [] | _::_::_ | [_] =>
    simp only [routeM,routeCost,Meter.next,unitOp,Meter.both,connectCheckM_steps,checkM_steps,
      endpointFM_out,endpointFM_steps]

assert_kernel_only routeM_out
assert_kernel_only routeM_steps
end

section
variable {α : Type} [DecidableEq α] (D : Formula α) (p : Potential α)

/-- A plain polynomial needs no gate or elimination. -/
def inlineLevel : Formula (α ⊕ Unit) :=
  match p with
  | .poly e => (D.rename Sum.inl).and (.le (e.rename Sum.inl) (.var (.inr ())))
  | _ => levelFamily D p

def inlineLevelM :=
  (unitOp p).next fun
    | .poly e => (renameFM Sum.inl D).both (renameEM Sum.inl e)
        fun g v => g.and (.le v (.var (.inr ())))
    | other => levelFamilyM D other

def inlineCost :=
  let body := match p with
    | .poly e => formulaNodes D + exprNodes e + 1
    | _ => levelFamilyCost D p
  1 + body + 1

@[simp] theorem inlineLevelM_out : (inlineLevelM D p).out = inlineLevel D p := by
  cases p <;> simp only [inlineLevelM,inlineLevel,Meter.next,unitOp,Meter.both,renameEM_out,
    renameFM_out,levelFamilyM_out]

theorem inlineLevelM_steps : (inlineLevelM D p).steps = inlineCost D p := by
  cases p <;> simp only [inlineLevelM,inlineCost,Meter.next,unitOp,Meter.both,renameEM_steps,
    renameFM_steps,levelFamilyM_steps]

theorem inline_eq (b : Unit → ℝ) :
    ComponentCount.fibre (inlineLevel D p) b = ComponentCount.fibre (levelFamily D p) b := by
  cases p with
  | poly e =>
    ext z
    rw [ComponentCount.fibre,ComponentCount.fibre,Set.mem_setOf_eq,Set.mem_setOf_eq,levelFamily,
      Param.member_iff,inlineLevel,Formula.Holds,Formula.holds_rename,Formula.Holds,Expr.eval_rename]
    simp only [below,region,allowed,Set.mem_setOf_eq,Potential.Defined,and_true,Potential.val,
      Expr.eval]
  | bin | unary => rfl

assert_kernel_only inline_eq
end


variable {I : Type} [DecidableEq I] (atoms : List I) (cs : List (Constraint I))
  (p : Potential (UniversalStereo.Coord I)) (x y : UniversalStereo.Coord I → ℚ)

def directM (a : ℚ) :=
  ((stereoVarsM atoms).both (stereoCompileM atoms cs) Prod.mk).next fun d =>
    ((inlineLevelM d.2 p).next (coverM () d.1)).next
      (routeM d.1 (fun i => .rat (x i)) (fun i => .rat (y i)) () (fun _ => a))

def directCost :=
  let names := coordinates atoms
  let D := UniversalStereo.compile atoms cs
  let f := inlineLevel D p
  1 + atoms.length * 11 + (stereoCompileM atoms cs).steps + 1 +
    (inlineCost D p + coverCost () names f + 1 +
      routeCost names (fun i => .rat (x i)) (fun i => .rat (y i)) () (cover () names f) + 1) + 1

theorem directM_eq [Fintype I] (full : ∀ i, i ∈ atoms) (a : ℚ) :
    (directM atoms cs p x y a).out = (ringPathM atoms cs p x y a).out := by
  simp only [directM,Meter.next,Meter.both,stereoVarsM_out,stereoCompileM_out,inlineLevelM_out,
    coverM_out,routeM_out,ringPathM,checkM_out,ringSpectrumM_out,spectrum]
  rw [← motion,Bool.eq_iff_iff,Formula.check_iff,Formula.check_iff,
    motion_iff _ _ _ _ _ (covers_coordinates atoms full),
    motion_iff _ _ _ _ _ (covers_coordinates atoms full),inline_eq]

theorem directM_spec [Fintype I] (full : ∀ i, i ∈ atoms) (a : ℚ) :
    let t := directM atoms cs p x y a
    (t.out = true ↔ (a : ℝ) ∈ levels cs p x y) ∧ t.steps = directCost atoms cs p x y := by
  refine ⟨by rw [directM_eq _ _ _ _ _ full]; exact (ringPathM_spec atoms cs p x y full a).1,?_⟩
  simp only [directM,Meter.next,Meter.both,stereoVarsM_out,stereoCompileM_out,
    stereoVarsM_steps,inlineLevelM_out,inlineLevelM_steps,coverM_out,coverM_steps,
    routeM_steps,directCost]

assert_kernel_only directM_eq
assert_kernel_only directM_spec
end TetraStereo.Combinatorics.Universal.Cell

namespace TetraStereo.Combinatorics.Universal.Cell.DirectReplay

private def chain := [[false,true,false],[true,false,true],[false,true,false]]
private def seed := [true,false,false]
#guard (Cover.boolReachM seed chain 1).out == [true,true,false]
#guard (Cover.boolReachM seed chain 2).out == [true,true,true]
#guard (Cover.boolReachM seed chain 2).steps == 59

-- With no atoms the only placement has constant energy zero.
private def emptyEnd (i : Empty × Fin 3) : ℚ := nomatch i.1
private def emptyTest := directM (I := Empty) [] [] (.poly 0) emptyEnd emptyEnd
#guard !(emptyTest (-1)).out
#guard (emptyTest 0).out
#guard (emptyTest 1).out

end TetraStereo.Combinatorics.Universal.Cell.DirectReplay

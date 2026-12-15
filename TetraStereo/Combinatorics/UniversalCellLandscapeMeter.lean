import TetraStereo.Combinatorics.UniversalCellLandscape
import TetraStereo.Combinatorics.UniversalCellCoverMeter
import TetraStereo.Combinatorics.UniversalCellThresholdMeter
import TetraStereo.Combinatorics.UniversalCellAlgebraicMeter

/-!
# Work for the endpoint-independent barrier catalogue

The existential endpoint blocks are eliminated after compiling motion,
so the cost of those eliminations is on the full expanded path formula.
The output includes an exact membership formula as well as coefficients.
Some real roots of the polynomial may be extraneous.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open Energy Energy.Scale HexagonCage.Runtime Work

namespace Merges

variable {α : Type} [DecidableEq α] (xs : List α) (f : Formula (α ⊕ Unit))

def earlyM :=
  (renameFM (Sum.elim left (fun _ => trial)) f).both
    (renameFM (Sum.elim right (fun _ => trial)) f)
      fun l r => (Formula.lt (.var trial) (.var height)).and (l.and r)

def moveCost :=
  motionCost trial xs (f.rename (Sum.elim Sum.inl (fun _ => .inr trial)))
    (Expr.var ∘ left) (Expr.var ∘ right)

def atM :=
  let rename := Sum.elim Sum.inl (fun _ : Unit => .inr (trial (α := α)))
  let path := (renameFM rename f).next fun g =>
    motionM trial xs g (Expr.var ∘ left) (Expr.var ∘ right)
  path.localOp fun P =>
    (P.imp (.le (.var height) (.var trial))).and ((Formula.lt (.var height) (.var trial)).imp P)

def bothM :=
  ((earlyM f).next (someFM [()] fixed)).both
    ((atM xs f).next (everyFM [()] fixed)) Formula.and

def bothCost :=
  let lo := formulaNodes f + formulaNodes f + 1 + someCost [()] (earlyF f) + 1
  let hi := formulaNodes f + moveCost xs f + 1 + 1 + everyCost [()] (atF xs f) + 1
  lo + hi + 1

def catalogueM :=
  ((bothM xs f).next (someFM xs (.inr ()))).next (someFM xs ())

def catalogueCost :=
  bothCost xs f + someCost xs (bothF xs f) + 1 +
    someCost xs (someF xs (.inr ()) (bothF xs f)) + 1

@[simp] theorem bothM_out : (bothM xs f).out = bothF xs f := by
  simp only [bothM,earlyM,atM,Meter.next,Meter.both,Meter.localOp,renameFM_out,
    motionM_out,someFM_out,everyFM_out,bothF,earlyF,atF,pathF]

theorem bothM_steps : (bothM xs f).steps = bothCost xs f := by
  simp only [bothM,earlyM,atM,Meter.next,Meter.both,Meter.localOp,renameFM_out,
    renameFM_steps,motionM_out,motionM_steps,someFM_steps,everyFM_steps,bothCost,moveCost,
    earlyF,atF,pathF]

@[simp] theorem catalogueM_out : (catalogueM xs f).out = catalogue xs f := by
  simp only [catalogueM,Meter.next,bothM_out,someFM_out,catalogue]

theorem catalogueM_steps : (catalogueM xs f).steps = catalogueCost xs f := by
  simp only [catalogueM,Meter.next,bothM_out,bothM_steps,someFM_out,someFM_steps,catalogueCost]

assert_kernel_only catalogueM_out
assert_kernel_only catalogueM_steps
end Merges

variable {α : Type} [DecidableEq α] (xs : List α) (D : Formula α) (p : Potential α)

def heightsM :=
  ((levelFamilyM D p).next (Merges.catalogueM xs)).next fun F =>
    (cutCoeffsM F).localOp (fun q => (F,q))

def heightsCost :=
  levelFamilyCost D p + Merges.catalogueCost xs (levelFamily D p) + 1 +
    (cutCoeffsCost (heights D p xs) + 1) + 1

@[simp] theorem heightsM_out :
    (heightsM xs D p).out = (heights D p xs,cutCoeffs (heights D p xs)) := by
  simp only [heightsM,Meter.next,Meter.localOp,levelFamilyM_out,Merges.catalogueM_out,
    cutCoeffsM_out,heights]

theorem heightsM_steps : (heightsM xs D p).steps = heightsCost xs D p := by
  simp only [heightsM,Meter.next,Meter.localOp,levelFamilyM_out,levelFamilyM_steps,
    Merges.catalogueM_out,Merges.catalogueM_steps,cutCoeffsM_steps,heightsCost,heights]

assert_kernel_only heightsM_out
assert_kernel_only heightsM_steps
end TetraStereo.Combinatorics.Universal.Cell

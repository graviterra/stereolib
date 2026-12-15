import TetraStereo.Combinatorics.UniversalModeCheck

/-! # Cubic decision for a rational cyclic profile

We charge modular operations, rational arithmetic, indexed reads,
loop traversals and both table constructions. The result decides
existence. It does not compute coordinates.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip HexagonCage.Runtime Universal.Flip.Fan UniversalStereo
open scoped InnerProductSpace
variable {n : ℕ} [NeZero n]

abbrev Grid (k : ℕ) := Vector (Vector ℚ k) k
def lookup (g : Grid n) : QGram n := fun i j => (g.get i).get j

def cycleM (d : Fin n → ℚ) : Meter (Grid n) :=
  tabulateM fun i => tabulateM fun j => (unitOp (j-i)).localOp d

def anchorM (d : Fin n → ℚ) (D : QGram n) : Meter (Grid n) :=
  tabulateM fun i => tabulateM fun j =>
    (((unitOp (d i)).both (unitOp (d j)) (· + ·)).both (unitOp (D i j)) (· - ·)).localOp (· / 2)

omit [NeZero n] in
theorem cycleM_out (d : Fin n → ℚ) : lookup (cycleM d).out = cyclic d := by
  funext i j
  rw [lookup,cycleM,tabulateM_get,tabulateM_get]
  rfl

omit [NeZero n] in
theorem anchorM_out (d : Fin n → ℚ) : lookup (anchorM d (cyclic d)).out = anchored d := by
  funext i j
  rw [lookup,anchorM,tabulateM_get,tabulateM_get]
  rfl

def positiveM (d : Fin n → ℚ) : Meter Bool :=
  (tipIndicesM n).next fun xs => forAll xs fun i =>
    (unitOp (decide (i = 0))).or (unitOp (decide (0 < d i)))

theorem positiveM_iff (d : Fin n → ℚ) : (positiveM d).out = true ↔ Pos d := by
  simp only [positiveM,Meter.next,tipIndicesM_out,forAll,List.all_eq_true,List.mem_finRange,
    Meter.or,Meter.both,unitOp,Bool.or_eq_true,decide_eq_true_eq,true_implies,Pos]
  exact forall_congr' fun i => or_iff_not_imp_left

def fitM (d : Fin n → ℚ) (D : QGram n) : Meter Bool :=
  (anchorM d D).next fun g => ((unitOp (decide (d 0 = 0))).and (psdM (lookup g))).and (positiveM d)

theorem fitM_iff (d : Fin n → ℚ) : (fitM d (cyclic d)).out = true ↔
    (d 0 = 0 ∧ (psdM (anchored d)).out = true) ∧ Pos d := by
  simp only [fitM,Meter.next,Meter.and,Meter.both,unitOp,anchorM_out,
    Bool.and_eq_true,decide_eq_true_eq,positiveM_iff]

def decideM (d : Fin n → ℚ) (pairs : List (Quad (Fin n))) : Meter Bool :=
  (cycleM d).next fun t =>
    (fitM d (lookup t)).and (forAll pairs fun q =>
      Atlas.separatedM (lookup t) q.1 q.2.1 q.2.2.1 q.2.2.2)

theorem decideM_iff (d : Fin n → ℚ) (pairs : List (Quad (Fin n))) :
    (decideM d pairs).out = true ↔ Spatial d pairs := by
  simp only [decideM,Meter.next,Meter.and,Meter.both,cycleM_out,Bool.and_eq_true,fitM_iff,
    forAll,List.all_eq_true,Atlas.separatedM_out,spatial_iff,Legal,and_assoc]

omit [NeZero n] in
theorem cycleM_steps (d : Fin n → ℚ) : (cycleM d).steps = loop n (loop n 2) := by
  simp only [cycleM,tabulateM,Meter.localOp,unitOp,cells_const,List.length_finRange]

def fitCost (k : ℕ) := 3*k^3 + 7*k^2 + 17*k + 9

theorem fitM_steps (d : Fin n → ℚ) (D : QGram n) : (fitM d D).steps = fitCost n := by
  simp only [fitM,Meter.next,Meter.and,Meter.both,psdM_steps_eq,positiveM,tipIndicesM_steps,
    tipIndicesM_out,forAll,Meter.or,anchorM,tabulateM,Meter.localOp,unitOp,cells_const,
    List.length_finRange,loop,psdCost,fitCost]
  ring

def decideCost (k r : ℕ) := 3*k^3 + 10*k^2 + 19*k + 2044*r + 13

theorem decideM_steps (d : Fin n → ℚ) (pairs : List (Quad (Fin n))) :
    (decideM d pairs).steps = decideCost n pairs.length := by
  simp only [decideM,Meter.next,Meter.and,Meter.both,cycleM_steps,fitM_steps,forAll,
    Atlas.separatedM_steps,cells_const,loop,fitCost,decideCost]
  ring

assert_kernel_only cycleM_out
assert_kernel_only anchorM_out
assert_kernel_only positiveM_iff
assert_kernel_only fitM_iff
assert_kernel_only decideM_iff
assert_kernel_only cycleM_steps
assert_kernel_only fitM_steps
assert_kernel_only decideM_steps

#guard (decideM ![0,1,2,1] [(0,1,2,3)]).out
#guard (decideM ![0,4,3,1,3,4] []).out
#guard !(decideM ![0,4,3,1,3,4] [(0,1,3,4)]).out
#guard !(decideM ![0,1,1,1] [(0,1,1,2)]).out

end TetraStereo.Combinatorics.Universal.Mode

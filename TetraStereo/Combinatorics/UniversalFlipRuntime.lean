import TetraStereo.Combinatorics.UniversalFlipRuntimeCoordinates

/-!
# Exact rational path decision for two labelled Cartesian inputs

The result distinguishes endpoint rejection from disconnected valid
endpoints. The meter is eager, even on invalid input. Orientation uses
three displacements at six steps each, three continuation steps and
the 14 arithmetic operations of the triple product.
-/

namespace TetraStereo.Combinatorics.Universal.Flip
open HexagonStrip HexagonCage.Runtime UniversalStereo

private def displacementM (u v : QVec) : Meter QVec :=
  (unitOp (u 0 - v 0)).next fun x =>
  (unitOp (u 1 - v 1)).next fun y =>
  (unitOp (u 2 - v 2)).localOp fun z => ![x,y,z]

def orientM (p : QPose) : Meter ℚ :=
  (displacementM (p 1) (p 0)).next fun a =>
  (displacementM (p 2) (p 0)).next fun b =>
  (displacementM (p 3) (p 0)).next fun c =>
    let term := fun i j k =>
      ((unitOp (b j*c k)).both (unitOp (b k*c j)) (· - ·)).localOp (a i * ·)
    ((term 0 1 2).both (term 1 2 0) (· + ·)).both (term 2 0 1) (· + ·)

theorem orientM_real (p : QPose) : ((orientM p).out : ℝ) = orient (cart p) := by
  simp only [orientM,displacementM,Meter.next,Meter.both,Meter.localOp,unitOp]
  have last (a b c : ℚ) : ![a,b,c] 2 = c := rfl
  simp [orient,volumeAt,cart,det,last]

theorem orientM_steps (p : QPose) : (orientM p).steps = 35 := rfl

def motionM (lo hi : Six) (p q : QPose) : Meter (Option Bool) :=
  let valid := (fitsM lo hi p).and (fitsM lo hi q)
  let same := ((orientM p).both (orientM q) (· * ·)).localOp fun d => decide (0 ≤ d)
  let result := same.or ((lockedM lo hi).localOp Bool.not)
  valid.both result fun ok path => if ok then some path else none

variable (lo hi : Six) (p q : QPose)

theorem motionM_steps : (motionM lo hi p q).steps = 618 := by
  simp only [motionM,Meter.both,Meter.and,Meter.or,Meter.localOp,fitsM_steps,
    orientM_steps,lockedM_steps]

theorem motionM_none :
    (motionM lo hi p q).out = none ↔
      ¬ (cart p ∈ region lo.table hi.table ∧ cart q ∈ region lo.table hi.table) := by
  simp [motionM,Meter.both,Meter.and,fitsM_iff]

theorem motionM_true :
    (motionM lo hi p q).out = some true ↔
      JoinedIn (region lo.table hi.table) (cart p) (cart q) := by
  by_cases h : cart p ∈ region lo.table hi.table ∧ cart q ∈ region lo.table hi.table
  · have eq : (0:ℚ) ≤ (orientM p).out * (orientM q).out ↔
        0 ≤ orient (cart p) * orient (cart q) := by
      rw [← orientM_real,← orientM_real]
      norm_cast
    rw [seven_motion h.1 h.2]
    simp [motionM,Meter.both,Meter.and,Meter.or,Meter.localOp,lockedM_out,eq,
      (fitsM_iff _ _ _).mpr h.1,(fitsM_iff _ _ _).mpr h.2]
  rw [(motionM_none lo hi p q).mpr h]
  exact iff_of_false (by simp) (fun m => h ⟨m.source_mem,m.target_mem⟩)

theorem motionM_false :
    (motionM lo hi p q).out = some false ↔
      (cart p ∈ region lo.table hi.table ∧ cart q ∈ region lo.table hi.table) ∧
      ¬ JoinedIn (region lo.table hi.table) (cart p) (cart q) := by
  rw [← motionM_true,← not_not (a := cart p ∈ region lo.table hi.table ∧
    cart q ∈ region lo.table hi.table),← motionM_none]
  cases (motionM lo hi p q).out with
  | none => simp
  | some z => cases z <;> simp

assert_kernel_only orientM_real
assert_kernel_only orientM_steps
assert_kernel_only motionM_steps
assert_kernel_only motionM_none
assert_kernel_only motionM_true
assert_kernel_only motionM_false

end TetraStereo.Combinatorics.Universal.Flip

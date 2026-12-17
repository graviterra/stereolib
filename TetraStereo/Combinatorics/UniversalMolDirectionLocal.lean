import TetraStereo.Combinatorics.UniversalMolDirectionSource
import TetraStereo.Combinatorics.UniversalMolDirectionGeometry

/-!
# Two carriers at one end of a double bond

An arrow is read outwards from the endpoint. A lone mark on the second
carrier sets the opposite bit on the first. No marks leave the end free.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDirection
open OneCenter HexagonStrip

def reading (x y : Bool) := if x = y then Geometry.Z else Geometry.E

structure Arm where
  id : ℕ
  mark : Option Bool
  single : Bool

def arm (a b : ℕ) (e : RawBond) : Option Arm :=
  let out (i : ℕ) := if i == b then none else
    some (Arm.mk i (side e a) (e.kind.order == 1 && e.kind != .aromatic))
  if e.source == a then out e.target else if e.target == a then out e.source else none

def arms (m : RawMolecule) (a b : ℕ) := m.bonds.filterMap (arm a b)

structure End (n : ℕ) where
  root : Fin n
  fst : Fin n
  snd : Fin n
  up : Option Bool

def Fits (x y t : Option Bool) : Prop :=
  (∀ b, x = some b → t = some b) ∧ (∀ b, y = some b → t = some (!b)) ∧
  (x = none → y = none → t = none)

def infer? : Option Bool → Option Bool → Option (Option Bool)
  | none, y => some (y.map (!·))
  | some x, none => some (some x)
  | some x, some y => if x = y then none else some (some x)

theorem infer_iff (x y t : Option Bool) : infer? x y = some t ↔ Fits x y t := by
  cases x with
  | none => cases y <;> simp [infer?,Fits,eq_comm]
  | some b =>
    cases y with
    | none => simp [infer?,Fits,eq_comm]
    | some c => cases b <;> cases c <;> cases t <;> simp [infer?,Fits,eq_comm]

def End.Valid {n : ℕ} (z : End n) (a : ℕ) (xs : List Arm) : Prop :=
  ∃ x y : Arm, xs = [x,y] ∧ z.root.val = a ∧ z.fst.val = x.id ∧ z.snd.val = y.id ∧
    x.id ≠ y.id ∧ x.single = true ∧ y.single = true ∧ Fits x.mark y.mark z.up

def end? (n a : ℕ) : List Arm → Option (End n)
  | [x,y] =>
    if h : a < n ∧ x.id < n ∧ y.id < n ∧ x.id ≠ y.id ∧ x.single ∧ y.single then
      (infer? x.mark y.mark).map fun u => ⟨⟨a,h.1⟩,⟨x.id,h.2.1⟩,⟨y.id,h.2.2.1⟩,u⟩
    else none
  | _ => none

theorem end_iff {n : ℕ} (z : End n) (a : ℕ) (xs : List Arm) :
    end? n a xs = some z ↔ z.Valid a xs := by
  constructor
  · unfold end?
    split
    · next x y =>
      split
      · next h =>
        intro he
        obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp he
        exact ⟨x,y,rfl,rfl,rfl,rfl,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,(infer_iff ..).mp ht⟩
      · simp
    · simp
  rcases z with ⟨⟨a',ha⟩,⟨i,hi⟩,⟨j,hj⟩,u⟩
  rintro ⟨x,y,rfl,rfl,rfl,rfl,ne,s,t,fit⟩
  simp [end?,ha,hi,hj,ne,s,t,(infer_iff ..).mpr fit]

theorem swap_fits (x y t : Option Bool) : Fits y x (t.map (!·)) ↔ Fits x y t := by
  rw [← infer_iff,← infer_iff]
  revert x y t
  decide +kernel

assert_kernel_only infer_iff
assert_kernel_only end_iff
assert_kernel_only swap_fits

end TetraStereo.Combinatorics.UniversalStereo.MolDirection

import TetraStereo.KernelOnly

/-! # Exact ambiguity of the twelve binary lifts

Bit i records the choice at cell i. We allow rotations, reversal and a
simultaneous complement. The observation is the six cyclic disagreement
counts for separations 1 through 6. No atomic coordinates enter this file.

The proposed representative list and four pairs below are certificates.
The checks quantify over all 4096 words and all representative pairs.
-/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift

def turn (w k : Nat) : Nat := ((w * 4097) >>> k) &&& 4095

/-- Reverse the order of the twelve sites, indexed from zero. -/
def mirror (w : Nat) : Nat :=
  let x := ((w &&& 0x555) <<< 1) ||| ((w >>> 1) &&& 0x555)
  let y := ((x &&& 0x333) <<< 2) ||| ((x >>> 2) &&& 0x333)
  ((y &&& 15) <<< 8) ||| (y &&& 240) ||| (y >>> 8)

private def leastTurn (w : Nat) : Nat :=
  (List.range 12).foldl (fun z k =>
    let v := turn w k
    min z (min v (4095 - v))) 4095

def canonical (w : Nat) : Nat := min (leastTurn w) (leastTurn (mirror w))

/-- Add the bits first in pairs, then in blocks of four, then across blocks. -/
def weight (w : Nat) : Nat :=
  let x := (w &&& 0x555) + ((w >>> 1) &&& 0x555)
  let y := (x &&& 0x333) + ((x >>> 2) &&& 0x333)
  (y &&& 15) + ((y >>> 4) &&& 15) + (y >>> 8)

def lag (w d : Nat) := weight (w ^^^ turn w d)

def profile (w : Nat) : List Nat :=
  [lag w 1, lag w 2, lag w 3, lag w 4, lag w 5, lag w 6]

def reps : List Nat := [
    0, 1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27, 31, 33,
    35, 37, 39, 43, 45, 47, 51, 55, 63, 65, 67, 69, 71, 73, 75,
    77, 79, 83, 85, 87, 91, 93, 95, 99, 103, 107, 111, 119, 133, 135,
    137, 139, 141, 143, 147, 149, 151, 153, 155, 157, 163, 165, 167, 171, 173,
    175, 179, 183, 187, 189, 195, 199, 203, 207, 215, 219, 231, 273, 275, 277,
    279, 283, 291, 293, 295, 297, 299, 301, 307, 309, 311, 313, 315, 325, 327,
    331, 333, 339, 341, 343, 347, 349, 355, 359, 363, 365, 371, 403, 411, 423,
    427, 455, 585, 587, 595, 597, 603, 619, 661, 683, 685, 691, 693, 715, 717,
    819, 1365 ]

def mate (w : Nat) : Nat :=
  if w = 83 then 139 else if w = 139 then 83 else
  if w = 107 then 151 else if w = 151 then 107 else
  if w = 179 then 295 else if w = 295 then 179 else
  if w = 283 then 313 else if w = 313 then 283 else w

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- A bounded check split in rows so no recursion needs depth 4096. -/
def allWords (f : Nat → Bool) : Bool :=
  (List.range 16).all fun i => (List.range 256).all fun j => f (256*i+j)

theorem word_spec {f : Nat → Bool} (h : allWords f = true) {w : Nat} (hw : w < 4096) :
    f w = true := by
  have a := List.all_eq_true.mp h (w / 256) (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a (w % 256) (List.mem_range.mpr (by omega))
  rwa [Nat.div_add_mod] at b

private def cover (w : Nat) : Bool :=
  reps.contains (canonical w) && profile w == profile (canonical w)

private def coverBlock (i : Nat) := (List.range 256).all fun j => cover (256*i+j)

private theorem coverOK0 : coverBlock 0 = true := by decide +kernel
private theorem coverOK1 : coverBlock 1 = true := by decide +kernel
private theorem coverOK2 : coverBlock 2 = true := by decide +kernel
private theorem coverOK3 : coverBlock 3 = true := by decide +kernel
private theorem coverOK4 : coverBlock 4 = true := by decide +kernel
private theorem coverOK5 : coverBlock 5 = true := by decide +kernel
private theorem coverOK6 : coverBlock 6 = true := by decide +kernel
private theorem coverOK7 : coverBlock 7 = true := by decide +kernel
private theorem coverOK8 : coverBlock 8 = true := by decide +kernel
private theorem coverOK9 : coverBlock 9 = true := by decide +kernel
private theorem coverOK10 : coverBlock 10 = true := by decide +kernel
private theorem coverOK11 : coverBlock 11 = true := by decide +kernel
private theorem coverOK12 : coverBlock 12 = true := by decide +kernel
private theorem coverOK13 : coverBlock 13 = true := by decide +kernel
private theorem coverOK14 : coverBlock 14 = true := by decide +kernel
private theorem coverOK15 : coverBlock 15 = true := by decide +kernel

private theorem coverCheck : allWords cover = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all coverBlock = true
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    coverOK0, coverOK1, coverOK2, coverOK3, coverOK4, coverOK5, coverOK6, coverOK7,
    coverOK8, coverOK9, coverOK10, coverOK11, coverOK12, coverOK13, coverOK14, coverOK15]

theorem normalize {w : Nat} (h : w < 4096) :
    canonical w ∈ reps ∧ profile w = profile (canonical w) := by
  simpa only [cover, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] using word_spec coverCheck h

theorem census :
    reps.length = 122 ∧ reps.Nodup ∧
    (reps.map profile).eraseDups.length = 118 ∧
    reps.all (fun w => w < 4096 && canonical w == w) = true := by
  decide +kernel

private theorem pairCheck : reps.all (fun u => reps.all (fun v =>
    (profile u == profile v) == (u == v || mate u == v))) = true := by
  decide +kernel

theorem tied {u v : Nat} (hu : u ∈ reps) (hv : v ∈ reps) :
    profile u = profile v ↔ u = v ∨ mate u = v := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp pairCheck _ hu) _ hv
  rw [← beq_iff_eq, beq_iff_eq.mp h, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]

theorem all_ties {x y : Nat} (hx : x < 4096) (hy : y < 4096) :
    profile x = profile y ↔
      canonical x = canonical y ∨ mate (canonical x) = canonical y := by
  rw [(normalize hx).2, (normalize hy).2]
  exact tied (normalize hx).1 (normalize hy).1

assert_kernel_only normalize
assert_kernel_only census
assert_kernel_only tied
assert_kernel_only all_ties

end TetraStereo.Combinatorics.Universal.Mode.Lift

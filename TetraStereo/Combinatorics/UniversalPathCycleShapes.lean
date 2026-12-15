import TetraStereo.Combinatorics.UniversalPathCycleTables
import TetraStereo.Combinatorics.UniversalPlaneGeometryBasis

/-!
# Four proper-motion classes and independent local handedness

A code records whether to reverse the local volumes on windows through
site zero and on windows through site four, respectively. Switching
both bits reflects the shape. Switching exactly one changes the table.
No identification of labels by chemical or graph symmetry is made.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
open HexagonStrip HexagonCage Atlas.Height
noncomputable section

abbrev Code := Bool × Bool

def pose (w : Code) : Label → V :=
  if w.1 then -point (w.1 ^^ w.2) else point (w.1 ^^ w.2)

def window (q : Label → V) (i : Label) := volumeAt i q (i+1) (i+2) (i+3)

def through4 (i : Label) := decide (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4)

def choice (w : Code) (i : Label) := if through4 i then w.2 else w.1

theorem pose_table (w : Code) : table (pose w) = table (point (w.1 ^^ w.2)) := by
  rw [pose]
  split
  · exact funext fun i => funext fun j => Atlas.neg_distance _ i j
  rfl

theorem pose_reads (w : Code) : Reads (pose w) := by
  intro i j near
  rw [pose_table]
  exact reads _ _ _ near

private theorem windows (flip : Bool) (i : Label) : window (point flip) i =
    if through4 i && flip then -volume false i else volume false i := by
  change volume flip i = _
  rw [volume_formula,volume_formula]
  cases flip <;> fin_cases i <;>
    norm_num [through4,z,Fin.ext_iff,Matrix.cons_val_two]

theorem pose_window (w : Code) (i : Label) : window (pose w) i =
    if choice w i then -volume false i else volume false i := by
  have neg (p : Label → V) : window (-p) i = -window p i :=
    Atlas.volume_neg i p (i+1) (i+2) (i+3)
  rcases w with ⟨b,c⟩
  cases b <;> cases c <;> cases eq : through4 i <;> simp [pose,choice,neg,windows,eq]

def hand (q : Label → V) (i : Label) := decide (0 < window q i)

theorem pose_hand (w v : Code) (i : Label) :
    hand (pose w) i = hand (pose v) i ↔ choice w i = choice v i := by
  have nz := nonflat false i
  unfold hand
  rw [pose_window,pose_window]
  rcases lt_or_gt_of_ne nz with neg | pos
  · have a : 0 < -volume false i := neg_pos.mpr neg
    cases choice w i <;> cases choice v i <;> simp [a,not_lt.mpr neg.le]
  have a : ¬ 0 < -volume false i := not_lt.mpr (neg_nonpos.mpr pos.le)
  cases choice w i <;> cases choice v i <;> simp [pos,a]

abbrev Model := {p : Label → V // Reads p}

def rigid : Setoid Model where
  r p q := Proper p.val q.val
  iseqv := by
    refine ⟨fun p => ?_,fun {p q} h => ?_,fun {p q r} h g => ?_⟩
    · exact (sameShape_iff 0 _ _).mp ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
    · obtain ⟨d,v⟩ := (sameShape_iff 0 _ _).mpr h
      exact (sameShape_iff 0 _ _).mp ⟨fun i j => (d i j).symm,fun i j k => (v i j k).symm⟩
    obtain ⟨d,v⟩ := (sameShape_iff 0 _ _).mpr h
    obtain ⟨e,w⟩ := (sameShape_iff 0 _ _).mpr g
    exact (sameShape_iff 0 _ _).mp
      ⟨fun i j => (d i j).trans (e i j), fun i j k => (v i j k).trans (w i j k)⟩

abbrev Shapes := Quotient rigid

def orbit (p : Model) : Shapes := Quotient.mk _ p
def coded (w : Code) := orbit ⟨pose w,pose_reads w⟩

theorem orbit_eq (p q : Model) : orbit p = orbit q ↔ Proper p.val q.val :=
  ⟨Quotient.exact,Quotient.sound (s := rigid) (a := p) (b := q)⟩

theorem classify {q : Label → V} (r : Reads q) : ∃ w, Proper q (pose w) := by
  obtain ⟨b,eq⟩ : ∃ b, table q = table (point b) := by
    rcases full_iff.mp r with e|e
    · exact ⟨false,e.symm⟩
    exact ⟨true,e.symm⟩
  rcases Atlas.proper_or_neg (p := q) (q := point b)
      (fun i j => congrFun (congrFun eq i) j) with h|h
  · exact ⟨(false,b),by simpa [pose] using h⟩
  exact ⟨(true,!b),by simpa [pose] using h⟩

theorem proper_hand {p q : Label → V} (h : Proper p q) (i : Label) : hand p i = hand q i := by
  rw [hand,hand,window,window,((sameShape_iff i p q).mpr h).2]

theorem codes_bijective : Function.Bijective coded := by
  constructor
  · intro w v e
    have motion : Proper (pose w) (pose v) := (orbit_eq _ _).mp e
    exact Prod.ext ((pose_hand w v 0).mp (proper_hand motion 0))
      ((pose_hand w v 4).mp (proper_hand motion 4))
  intro o
  refine Quotient.inductionOn o fun p => ?_
  obtain ⟨w,h⟩ := classify p.property
  exact ⟨w,((orbit_eq p _).mpr h).symm⟩

def shapeEquiv : Code ≃ Shapes := Equiv.ofBijective coded codes_bijective

theorem shape_count : Nat.card Shapes = 4 := by
  rw [← Nat.card_congr shapeEquiv,Nat.card_prod]
  simp

assert_kernel_only pose_table
assert_kernel_only pose_window
assert_kernel_only pose_hand
assert_kernel_only classify
assert_kernel_only codes_bijective
assert_kernel_only shapeEquiv
assert_kernel_only shape_count
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Cycle

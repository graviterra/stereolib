import TetraStereo.Combinatorics.HexagonStrip

/-!
# Shared paths in two ideal six-rings

All hypotheses below are squared lengths of individual bonds and spans
of two successive bonds. There is no assumed normal form, torsion,
embedding or nonbonded-distance hypothesis.
-/

namespace TetraStereo.Combinatorics.HexagonFrame

open HexagonStrip
open scoped InnerProductSpace
noncomputable section

structure Tetra (a b c : V) : Prop where
  aa : ‖a‖^2 = 1
  bb : ‖b‖^2 = 1
  cc : ‖c‖^2 = 1
  ab : ⟪a,b⟫_ℝ = -1/3
  ac : ⟪a,c⟫_ℝ = -1/3
  bc : ⟪b,c⟫_ℝ = -1/3

def fourth (a b c : V) : V := -(a+b+c)

def distal (a b c : V) (boat : Bool) : V :=
  if boat then (-5/3:ℝ) • c else a+b-c

/-- Three paths A-X-B, A-U-C-Z-B and A-W-D-Y-B. -/
structure Two (X A B U C Z W D Y : V) : Prop where
  ax : ‖A-X‖^2 = 1
  bx : ‖B-X‖^2 = 1
  ua : ‖U-A‖^2 = 1
  zb : ‖Z-B‖^2 = 1
  cu : ‖C-U‖^2 = 1
  cz : ‖C-Z‖^2 = 1
  wa : ‖W-A‖^2 = 1
  yb : ‖Y-B‖^2 = 1
  dw : ‖D-W‖^2 = 1
  dy : ‖D-Y‖^2 = 1
  ab : ‖A-B‖^2 = 8/3
  ux : ‖U-X‖^2 = 8/3
  zx : ‖Z-X‖^2 = 8/3
  wx : ‖W-X‖^2 = 8/3
  yx : ‖Y-X‖^2 = 8/3
  uw : ‖U-W‖^2 = 8/3
  zy : ‖Z-Y‖^2 = 8/3
  uz : ‖U-Z‖^2 = 8/3
  wy : ‖W-Y‖^2 = 8/3
  ca : ‖C-A‖^2 = 8/3
  cb : ‖C-B‖^2 = 8/3
  da : ‖D-A‖^2 = 8/3
  db : ‖D-B‖^2 = 8/3

/-- Three paths X-A-U-C, X-B-Z-C and X-W-Y-C. -/
structure Three (X A U C Z B W Y : V) : Prop where
  ax : ‖A-X‖^2 = 1
  bx : ‖B-X‖^2 = 1
  wx : ‖W-X‖^2 = 1
  ua : ‖U-A‖^2 = 1
  zb : ‖Z-B‖^2 = 1
  yw : ‖Y-W‖^2 = 1
  cu : ‖C-U‖^2 = 1
  cz : ‖C-Z‖^2 = 1
  cy : ‖C-Y‖^2 = 1
  ab : ‖A-B‖^2 = 8/3
  aw : ‖A-W‖^2 = 8/3
  bw : ‖B-W‖^2 = 8/3
  ux : ‖U-X‖^2 = 8/3
  zx : ‖Z-X‖^2 = 8/3
  yx : ‖Y-X‖^2 = 8/3
  ca : ‖C-A‖^2 = 8/3
  cb : ‖C-B‖^2 = 8/3
  cw : ‖C-W‖^2 = 8/3

end
end TetraStereo.Combinatorics.HexagonFrame

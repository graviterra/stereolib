import TetraStereo.Engine.RingAlkeneAuxiliary

/-! # How much of a fused triene is needed to answer one E/Z question?

The molecule, frame order and coordinate samples are transcribed from the
`fused` record in `validation/ring-chronology/random-rings/alkene-auxiliaries/cases.jsonl`.
The reading calculation follows `validation/ring-chronology/AlkeneAuxiliary.lean`.
Here we retain the complete rank reports for the comparison with their E/Z
projection. The equivalence on eight measured words does not assert that all
eight have a low-energy spatial realization.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingAlkeneForgetting
open OneCenter RingAlkeneAuxiliary

/-- Two ten-membered rings share C0=C1. Each exterior path contains one C=C. -/
def fused : RawMolecule where
  atoms := List.replicate 18 (.aliphatic .C) ++ List.replicate 28 (.aliphatic .H)
  bonds := ([(0,2,1),(2,3,1),(3,4,1),(4,5,1),(5,6,2),(6,7,1),(7,8,1),(8,9,1),(9,1,1),
    (0,10,1),(10,11,1),(11,12,1),(12,13,1),(13,14,2),(14,15,1),(15,16,1),(16,17,1),
    (17,1,1),(0,1,2),(2,18,1),(2,19,1),(3,20,1),(3,21,1),(4,22,1),(4,23,1),
    (5,24,1),(6,25,1),(7,26,1),(7,27,1),(8,28,1),(8,29,1),(9,30,1),(9,31,1),
    (10,32,1),(10,33,1),(11,34,1),(11,35,1),(12,36,1),(12,37,1),(13,38,1),
    (14,39,1),(15,40,1),(15,41,1),(16,42,1),(16,43,1),(17,44,1),(17,45,1)] :
    List (Nat × Nat × Nat)).map fun (p,q,k) => ⟨p,q,if k == 2 then .double else .single⟩

def first : RingAlkeneAuxiliary.Frame := ⟨5,6,4,24,7,25⟩
def second : RingAlkeneAuxiliary.Frame := ⟨13,14,12,38,15,39⟩
def central : RingAlkeneAuxiliary.Frame := ⟨0,1,2,10,9,17⟩

def report (x y c : Bool) : Option Report :=
  fromReadings? fused [(first,some x),(second,some y),(central,some c)] 0 1

/-- Compare the two remote physical pairings. Only on disagreement is the
central pairing needed. No ligand ranking, label or proof trace is an input. -/
def retain (x y c : Bool) : Option Bool := if x == y then none else some c

def label (c : Bool) : AlkeneEZ := if c then .Z else .E

def ranked (x c : Bool) : Report :=
  if x then ⟨⟨2,10,some 5⟩,⟨9,17,some 5⟩,label c⟩
  else ⟨⟨10,2,some 5⟩,⟨17,9,some 5⟩,label c⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

-- Separate kernel reductions keep the eight occurrence trees independent.
private theorem row0 : report false false false =
    (retain false false false).map (ranked false) := by decide +kernel

private theorem row1 : report false false true =
    (retain false false true).map (ranked false) := by decide +kernel

private theorem row2 : report false true false =
    (retain false true false).map (ranked false) := by decide +kernel

private theorem row3 : report false true true =
    (retain false true true).map (ranked false) := by decide +kernel

private theorem row4 : report true false false =
    (retain true false false).map (ranked true) := by decide +kernel

private theorem row5 : report true false true =
    (retain true false true).map (ranked true) := by decide +kernel

private theorem row6 : report true true false =
    (retain true true false).map (ranked true) := by decide +kernel

private theorem row7 : report true true true =
    (retain true true true).map (ranked true) := by decide +kernel

/-- All eight calls to the actual occurrence-specific Rule 3 reader.
On assignment both ends select the same path and decide at sphere V. -/
theorem fused_bits (x y c : Bool) :
    report x y c = (retain x y c).map (ranked x) := by
  cases x <;> cases y <;> cases c
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7

theorem descriptor (x y c : Bool) :
    (report x y c).map Report.ez = (retain x y c).map label := by
  rw [fused_bits]
  cases x <;> cases y <;> cases c <;> rfl

private theorem label_inverse (s : Option Bool) :
    (s.map label).map (fun z => z == .Z) = s := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

/-- Equality of the compressed data is necessary and sufficient. -/
theorem descriptor_eq_iff (x y c u v d : Bool) :
    (report x y c).map Report.ez = (report u v d).map Report.ez ↔
      retain x y c = retain u v d := by
  rw [descriptor,descriptor]
  constructor
  · intro h
    exact (label_inverse _).symm.trans
      ((congrArg (fun s : Option AlkeneEZ => s.map (fun z => z == .Z)) h).trans (label_inverse _))
  · intro h
    rw [h]

/-- Any other exact representation must allow all of `retain` to be recovered. -/
theorem representation_iff {α : Type} (encode : Bool → Bool → Bool → α) :
    (∃ read : α → Option AlkeneEZ, ∀ x y c,
      read (encode x y c) = (report x y c).map Report.ez) ↔
    (∃ decode : α → Option Bool, ∀ x y c,
      decode (encode x y c) = retain x y c) := by
  constructor
  · rintro ⟨read,h⟩
    refine ⟨fun a => (read a).map (fun z => z == .Z), fun x y c => ?_⟩
    simp only [h,descriptor,label_inverse]
  · rintro ⟨decode,h⟩
    refine ⟨fun a => (decode a).map label, fun x y c => ?_⟩
    simp only [h,descriptor]

theorem all_three (s : Option Bool) : ∃ x y c, retain x y c = s := by
  cases s with
  | none => exact ⟨false,false,false,rfl⟩
  | some b => exact ⟨false,true,b,rfl⟩

/-- The two remote possibilities are correlated. Either path can win. -/
def agree {α : Type} [DecidableEq α] (a b : Option α) : Option α :=
  if a = b then a else none

theorem correlated (c : Bool) :
    agree ((report true false c).map Report.ez) ((report false true c).map Report.ez) =
      some (label c) ∧
    agree (report true false c) (report false true c) = none ∧
    report true false c ≠ report false true c := by
  simp only [fused_bits]
  cases c <;> decide

/-- Allowing a common remote reading destroys the guarantee of a descriptor. -/
theorem independent (c : Bool) (z : AlkeneEZ) :
    ¬ ∀ x y, (report x y c).map Report.ez = some z := by
  intro h
  have tied := h false false
  rw [descriptor] at tied
  simp [retain] at tied

/-- The geometric input need only yield the three stated physical pairings.
There is no constraint on the remaining coordinates except the table size. -/
theorem spatial (g : SpatialConfiguration) (size : g.positions.length = fused.atomCount)
    (x y c : Bool) (hx : first.measure (fun v => g.positions[v]?) = some x)
    (hy : second.measure (fun v => g.positions[v]?) = some y)
    (hc : central.measure (fun v => g.positions[v]?) = some c) :
    fromRaw? fused g 0 1 = (retain x y c).map (ranked x) := by
  have fs : frames fused = [first,second,central] := by decide +kernel
  simpa [fromRaw?,size,fs,hx,hy,hc,report] using fused_bits x y c

private def positions (ps : List (Int × Int × Int)) : SpatialConfiguration :=
  ⟨ps.map fun (x,y,z) => ⟨(x : ℚ),(y : ℚ),(z : ℚ)⟩⟩

/-- Frozen Cartesian inputs `fused-10` and `fused-01`, both seed 73199.
Coordinates use the integer length unit of the source record. -/
def sample10 : SpatialConfiguration :=
  positions [(-2029,2657,7981),(-3065,-10716,8294),(-11908,13262,9943),
    (-26302,11186,9413),(-31077,6473,-4387),(-19456,1072,-11805),
    (-17161,-11347,-14815),(-27160,-21305,-10383),(-19667,-28905,645),
    (-14360,-19550,11030),(12349,8135,7903),(18368,14185,-3640),
    (33486,16669,-336),(39267,2831,2819),(31961,-7286,84),
    (32769,-22083,1475),(19410,-23921,10879),(9326,-17700,2781),
    (-9686,22266,3334),(-10119,17792,20239),(-31346,6425,17816),
    (-30641,21716,10023),(-38716,-960,-2884),(-35349,14758,-10301),
    (-11984,8533,-15085),(-8388,-14239,-20294),(-37078,-18615,-8344),
    (-27640,-28546,-19187),(-13381,-36165,-3833),(-27908,-34632,5763),
    (-11332,-26770,19514),(-23233,-14815,15757),(11059,17410,15420),
    (18848,2388,14618),(18001,10685,-13659),(14878,25235,-4646),
    (33533,22299,8948),(38192,21122,-9020),(49182,2463,7170),
    (22868,-4667,-6173),(30157,-27062,-7686),(40758,-26026,7335),
    (19767,-34956,11639),(23023,-20044,20168),(3941,-27800,-1585),
    (11770,-14162,-7376)]

def sample01 : SpatialConfiguration :=
  positions [(-2903,-3112,13269),(-1606,-16212,10916),(-16488,3064,12769),
    (-20640,12788,3019),(-16442,13448,-11020),(-16402,826,-19036),
    (-20862,-9608,-13059),(-22736,-23862,-16044),(-13712,-31505,-5596),
    (-13780,-25250,7804),(7714,6168,18038),(11287,17766,9236),
    (18879,14212,-3082),(32814,11050,1038),(37432,-1629,1182),
    (26979,-11407,-3012),(24127,-19428,9651),(10702,-24382,10477),
    (-24338,-3332,17108),(-15636,10031,22621),(-20569,23181,7114),
    (-32196,11237,2432),(-24224,19699,-16525),(-7324,19086,-12536),
    (-12597,1690,-29170),(-25831,-7388,-3061),(-33159,-27540,-15141),
    (-18989,-27292,-25835),(-4088,-33057,-10530),(-18451,-41542,-5439),
    (-12920,-34119,15150),(-23163,-20799,10654),(3590,11682,27423),
    (16063,736,22442),(2485,24181,8048),(18412,24707,14934),
    (20335,24406,-8631),(14043,8234,-10444),(39801,18716,4075),
    (47370,-4292,3960),(18560,-8371,-8406),(32808,-18140,-10170),
    (30340,-29148,7859),(29642,-15312,17891),(9373,-32450,2920),
    (10228,-30437,20258)]

/-- On two supplied Cartesian inputs the reader returns different senior
atoms at *both* ends, but in each case the central descriptor is Z. -/
theorem spatial_pair :
    fromRaw? fused sample10 0 1 = some (ranked true true) ∧
    fromRaw? fused sample01 0 1 = some (ranked false true) ∧
    agree ((fromRaw? fused sample10 0 1).map Report.ez)
      ((fromRaw? fused sample01 0 1).map Report.ez) = some .Z ∧
    agree (fromRaw? fused sample10 0 1) (fromRaw? fused sample01 0 1) = none := by
  have a := spatial sample10 (by decide +kernel) true false true
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b := spatial sample01 (by decide +kernel) false true true
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [a,b]
  decide

end TetraStereo.Engine.RingAlkeneForgetting
assert_kernel_only TetraStereo.Engine.RingAlkeneForgetting.fused_bits
assert_kernel_only TetraStereo.Engine.RingAlkeneForgetting.descriptor_eq_iff
assert_kernel_only TetraStereo.Engine.RingAlkeneForgetting.representation_iff
assert_kernel_only TetraStereo.Engine.RingAlkeneForgetting.all_three
assert_kernel_only TetraStereo.Engine.RingAlkeneForgetting.correlated
assert_kernel_only TetraStereo.Engine.RingAlkeneForgetting.independent
assert_kernel_only TetraStereo.Engine.RingAlkeneForgetting.spatial
assert_kernel_only TetraStereo.Engine.RingAlkeneForgetting.spatial_pair

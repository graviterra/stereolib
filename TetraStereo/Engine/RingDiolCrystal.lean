import TetraStereo.Engine.RingAlkeneStrictReadout

/-!
# A deposited cyclooctene crystal with opposite hands and a common E reading

M. Royzen, G. P. A. Yap and J. M. Fox, JACS 130 (2008), 3760–3761.
CIF 10.1021/ja8001919.s006, joef059a, 120 K, Pccn.
Figure S1 in 10.1021/ja8001919.s010 labels major 2c by relative configuration.
The reference member chosen for a relative name need not be the first CIF image.

These proofs are about the refined central values. C-bound H sites are riding
model positions. Neither uncertainties nor independent experimental determination
of the hydrogen positions are assumed. The graph and the two tetrahedral priority
orders are explicit inputs. The occurrence-based reader itself selects both
alkene seniors.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingDiolCrystal

open OneCenter RingAlkeneAuxiliary RingAlkeneStrictReadout
open LocalizedGenericMarkedRecalculation (readback?)

/-- Zero-based atom order C1–C8, O1, O2, H1, H2, H1A, H2A, H3A, H3B,
H4A, H4B, H5A, H6A, H7A, H7B, H8A, H8B. -/
def diol : RawMolecule where
  atoms := List.replicate 8 (.aliphatic .C) ++ List.replicate 2 (.aliphatic .O) ++
    List.replicate 14 (.aliphatic .H)
  bonds := ⟨4,5,.double⟩ :: ([(0,1),(1,2),(2,3),(3,4),(5,6),(6,7),(7,0),
    (0,8),(1,9),(8,10),(9,11),(0,12),(1,13),(2,14),(2,15),(3,16),(3,17),
    (4,18),(5,19),(6,20),(6,21),(7,22),(7,23)] : List (Nat × Nat)).map
      fun (i,j) => ⟨i,j,.single⟩

/-- Fractional coordinates times 10⁵ and orthorhombic cell lengths times
10⁴. The resulting Cartesian unit is 10⁻⁹ Å. -/
def xyz (x y z : ℚ) : CartesianPoint3 := ⟨94320*x,215110*y,77569*z⟩

def sites : List CartesianPoint3 :=
  [xyz 66291 63681 19947, xyz 54710 66887 7968, xyz 42295 69965 17714,
   xyz 30651 65348 23890, xyz 38356 60038 32188, xyz 43295 55300 22940,
   xyz 57546 52489 26570, xyz 68389 56641 16867, xyz 79882 66648 17598,
   xyz 61372 71704 (-1992), xyz 78720 69360 10200, xyz 63490 70230 (-11600),
   xyz 63350 64280 32220, xyz 50790 63690 (-90), xyz 37860 73100 10080,
   xyz 46130 72180 27880, xyz 24240 67380 32270, xyz 24950 63860 13990,
   xyz 39740 60060 44320, xyz 37680 53660 13850, xyz 57970 48160 22290,
   xyz 59520 52490 39110, xyz 78080 55470 20560, xyz 67630 55800 4360]

/-- Linear parts of the eight listed Pccn operations, after removing each
whole molecule's common translation. A true flag negates that coordinate. -/
def flip (b : Bool) (x : ℚ) := if b then -x else x

def image (a b c : Bool) : SpatialConfiguration :=
  ⟨sites.map fun p => ⟨flip a p.x, flip b p.y, flip c p.z⟩⟩

def original := image false false false
def inverted := image true true true

def frame : RingAlkeneAuxiliary.Frame := ⟨4,5,3,18,6,19⟩
def ranked : Report := ⟨⟨3,18,none⟩,⟨6,19,none⟩,.E⟩

/-- The supplied tetrahedral reference orders are O1,C2,C8,H1A and
O2,C1,C3,H2A. At each centre the other OH-bearing carbon comes before
the methylene carbon. -/
def hands (s : SpatialConfiguration) :=
  let g := fun i : Nat => s.positions[i]?
  (readback? g [8,1,7,12], readback? g [9,0,2,13])

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem admitted :
    RingAlkeneConfiguration.supportedWithIsotopes diol = true ∧
      frames diol = [frame] ∧ sites.length = 24 ∧ sites.Nodup := by
  decide +kernel

private theorem rank : fromReadings? diol [(frame,some false)] 4 5 = some ranked := by
  decide +kernel

theorem read_face {g : SpatialConfiguration} (len : g.positions.length = diol.atomCount)
    (face : frame.measure (fun i => g.positions[i]?) = some false) :
    fromRaw? diol g 4 5 = some ranked := by
  simpa [fromRaw?, len, admitted.2.1, face] using rank

theorem reports (a b c : Bool) :
    fromRaw? diol (image a b c) 4 5 = some ranked := by
  apply read_face
  · simp only [image, List.length_map, admitted.2.2.1]
    rfl
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem views (a b c : Bool) :
    view? diol (image a b c) 4 5 = some (.E, false) := by
  rw [view?, reports]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem both_hands (a b c : Bool) :
    hands (image a b c) =
      if (a ^^ b ^^ c) then (some .S, some .S) else (some .R, some .R) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem inversion_pair :
    fromRaw? diol original 4 5 = fromRaw? diol inverted 4 5 ∧
    hands original = (some .R, some .R) ∧ hands inverted = (some .S, some .S) := by
  rw [original, inverted, reports, reports, both_hands, both_hands]
  decide

assert_kernel_only admitted
assert_kernel_only read_face
assert_kernel_only reports
assert_kernel_only views
assert_kernel_only both_hands
assert_kernel_only inversion_pair

end TetraStereo.Engine.RingDiolCrystal

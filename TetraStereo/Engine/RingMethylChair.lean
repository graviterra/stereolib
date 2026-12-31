import TetraStereo.Engine.RingProtonSignal

/-!
# A same-path control in methylcyclohexane
RDKit 2025.09.6 MMFF94 minima with a constructed third geometry.
0 is the methyl C. Ring 1 through 6. On each CH2 the first hydrogen
is cis to the methyl group, the second trans, tested by signed volumes.
The sum over positions 3 and 5 does not require resolving the two arms.
All three examples are static input geometries, not observed populations.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingMethylChair
open RingGeometryScreen RingProtonSignal

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def atoms : List Element :=
  [.C, .C, .C, .C, .C, .C, .C, .H, .H, .H, .H, .H, .H, .H, .H, .H, .H, .H,
   .H, .H, .H]

def edges : List Edge :=
  [(0,1), (0,7), (0,8), (0,9), (1,2), (1,6), (1,10), (2,3),
   (2,11), (2,12), (3,4), (3,13), (3,14), (4,5), (4,15), (4,16),
   (5,6), (5,17), (5,18), (6,19), (6,20)]

def equatorial : Geometry :=
  [(2408347,-293081,-156482), (907596,-210789,-429032), (141545,-1208574,450128),
   (-1366750,-1107980,234212), (-1872005,315785,446085), (-1114565,1315093,-422792),
   (394144,1218485,-207956), (2782262,-1304786,-345801), (2959145,394766,-806627),
   (2639687,-35407,882631), (740931,-478677,-1480992), (367167,-1023754,1508272),
   (470686,-2230988,229411), (-1883255,-1788225,920756), (-1611857,-1434702,-783894),
   (-1757367,590158,1501995), (-2942562,365239,217554), (-1454438,2331999,-196421),
   (-1345050,1128875,-1478995), (634855,1548293,810875), (901485,1908269,-892927)]

def axial : Geometry :=
  [(1970484,-74942,-594976), (1007806,-408911,547915), (340094,853169,1113713),
   (-722189,1436960,183803), (-1758824,391005,-214287), (-1110028,-853463,-812177),
   (-47872,-1437999,117410), (1462661,382405,-1448977), (2744449,621133,-254255),
   (2473219,-980643,-950779), (1609370,-858922,1348540), (1095620,1616511,1334220),
   (-134232,600221,2070942), (-247707,1845388,-716022), (-1222260,2275419,682141),
   (-2461303,823601,-935564), (-2344488,106249,668615), (-662657,-605145,-1781624),
   (-1879991,-1608879,-1006930), (433122,-2295928,-367086), (-545275,-1827229,1015376)]

def tilted : Geometry :=
  [(1970484,-74942,-594976), (1007806,-408911,547915), (340094,853169,1113713),
   (-722189,1436960,183803), (-1758824,391005,-214287), (-1110028,-853463,-812177),
   (-47872,-1437999,117410), (1462661,382405,-1448977), (2744449,621133,-254255),
   (2473219,-980643,-950779), (1609370,-858922,1348540), (1095620,1616511,1334220),
   (-134232,600221,2070942), (-247707,1845388,-716022), (-1213231,2283111,678102),
   (-2461303,823601,-935564), (-2344488,106249,668615), (-662657,-605145,-1781624),
   (-1873356,-1613050,-1016586), (433122,-2295928,-367086), (-545275,-1827229,1015376)]

def samples := [equatorial, axial, tilted]

def tight (g : Geometry) : Bool :=
  admitted atoms edges g &&
  edges.all (fun e =>
    let r := d2 g e.1 e.2
    if e.2 < 7 then decide (1520000^2 ≤ r ∧ r ≤ 1540000^2)
    else decide (1090000^2 ≤ r ∧ r ≤ 1100000^2)) &&
  (List.range 7).all (fun i =>
    everyPair (angleOK (27,40) (get g i)) ((neighbors edges i).map (get g))) &&
  everyPair (fun i j =>
    let ns := neighbors edges i
    let b := if j < 7 then 2950000 else if i < 7 then 2700000 else 2350000
    ns.contains j || ns.any (fun k => (neighbors edges j).contains k) ||
      decide (b^2 ≤ d2 g i j)) (List.range 21)

def assignments (g : Geometry) : Bool :=
  (List.range 6).all fun n =>
    let i := n + 1
    let j := (n+5)%6+1
    let k := (n+1)%6+1
    let a := if i = 1 then 0 else 2*i+7
    decide (0 < vol g j k a i ∧ vol g j k (2*i+8) i < 0)

theorem screen : atoms.length = 21 ∧ edges.length = 21 ∧ valenceOK atoms edges [] = true ∧
    samples.all (fun g => tight g && assignments g) = true := by decide +kernel

theorem preserves :
    edges.all (fun e => d2 axial e.1 e.2 == d2 tilted e.1 e.2) = true ∧
    (List.range 21).all (fun i => decide (dist2 (get axial i) (get tilted i) ≤ 12540^2) &&
      (i == 14 || i == 18 || get axial i == get tilted i)) = true := by decide +kernel

/-- Chair test using the plane through ring carbons 2,3,6. The fourth
central carbon, 5, is nearly coplanar. The flap carbons 1 and 4 have
opposite signs. Bound the normal projection of the C1–Me bond. -/
def chair (g : Geometry) (ax : Bool) : Bool :=
  let v := fun i => vol g 3 6 i 2
  let a := diff (get g 3) (get g 2)
  let b := diff (get g 6) (get g 2)
  let n := fun e => (triple a b e).natAbs ^ 2
  let area := n (1,0,0) + n (0,1,0) + n (0,0,1)
  let h := (v 0 - v 1).natAbs ^ 2
  decide (0 < area ∧ (v 5).natAbs^2 < 10^2*area ∧ v 1*v 4 < 0 ∧
      600000^2*area < (v 1).natAbs^2 ∧ 600000^2*area < (v 4).natAbs^2) &&
    if ax then decide (1500000^2*area < h) else decide (h < 70000^2*area)

theorem chairs : chair equatorial false = true ∧ chair axial true = true ∧
    chair tilted true = true := by decide +kernel

def short (g : Geometry) := signal g 16 14 + signal g 16 18
def long (g : Geometry) := signal g 15 14 + signal g 15 18
def remote (g : Geometry) := signal g 16 12 + signal g 16 20

theorem longer : samples.all (fun g =>
    [14,18].all fun j => [14,18].all fun k =>
      decide (d2 g 16 j < d2 g 15 k ∧ d2 g 16 j < d2 g 16 (2*k-16))) = true := by
  decide +kernel

def fraction := (short equatorial - short tilted) / (short axial - short tilted)

theorem match_short :
    short tilted < short equatorial ∧ short equatorial < short axial ∧
    8755/100000 < fraction ∧ fraction < 8756/100000 ∧
    fraction*short axial + (1-fraction)*short tilted = short equatorial := by
  decide +kernel

theorem contrasts : 2449 < long equatorial ∧ long equatorial < 2450 ∧
    8034 < long tilted ∧ long tilted < long axial ∧
    remote tilted = remote axial ∧ 17 * remote equatorial < remote axial ∧
    23 * (short axial - short equatorial) < remote axial - remote equatorial := by
  decide +kernel

/-- A separate control uses just the unmodified MMFF minima. A common
5% upper allowance admits both short predictions, whereas axial exceeds
three times the equatorial signal in the other C4 channel. -/
theorem unmodified : short equatorial < short axial ∧
    short axial < 105/100*short equatorial ∧
    3 * long equatorial < long axial := by
  decide +kernel

assert_kernel_only unmodified
assert_kernel_only screen
assert_kernel_only preserves
assert_kernel_only chairs
assert_kernel_only longer
assert_kernel_only match_short
assert_kernel_only contrasts
end TetraStereo.Engine.RingMethylChair

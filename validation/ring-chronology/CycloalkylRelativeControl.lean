import TetraStereo.Engine.RingCyclicPendant
import RingLigandReflection
import CyclicOximePair

namespace CycloalkylRelativeControl
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine
open CertifiedLocalizedCIPInput LocalizedGenericMarkedRecalculation LocalizedMarkedTerminalGaugeSwap
open private raw from CyclicOximePair

private def cyclopropylOxime : RawMolecule :=
  let m := raw 4 3 false
  ({m with bonds := ⟨6,8,.single⟩ :: m.bonds} : RawMolecule).withExplicitHydrogens

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem cyclopropyl_reflection :
    (RingCycloalkylPendant.check? cyclopropylOxime 2 6).map (fun c => c.cycle.tip) = some 6 := by decide

/-- A cyclobutanone oxime carrying a 4-methylcyclohexyl pendant. -/
private def molecule : RawMolecule :=
  let parent := raw 4 6 false
  ({parent with
    atoms := parent.atoms ++ [AtomSpec.aliphatic .C]
    bonds := ⟨6,11,.single⟩ :: ⟨9,12,.single⟩ :: parent.bonds} : RawMolecule).withExplicitHydrogens

private def pairs := [(7,11),(8,10),(20,27),(21,28),(22,25),(23,26)]
private def reflection := RingLigandReflection.exchange pairs
private def near := [7,11,2,19]
private def far := [8,10,12,24]

private def sameHand (x y : Option RS) : Option Bool := do
  let a ← x
  let b ← y
  return a == b

/-- A simultaneous transposition leaves the comparison of two measured
hands invariant, including when either determinant vanishes. -/
theorem simultaneous (x y : Option RS) :
    sameHand (x.map RS.swap) (y.map RS.swap) = sameHand x y := by
  rcases x with _|⟨_|_⟩ <;> rcases y with _|⟨_|_⟩ <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem two_centers :
    RingLigandExchange.Exchange molecule reflection ∧
    RingSilentPair.Neighbors molecule 6 near ∧ RingSilentPair.Neighbors molecule 9 far ∧
    ∀ g : Geometry,
      readback? g (near.map reflection) = (readback? g near).map RS.swap ∧
      readback? g (far.map reflection) = (readback? g far).map RS.swap ∧
      sameHand (readback? g (near.map reflection)) (readback? g (far.map reflection)) =
        sameHand (readback? g near) (readback? g far) := by
  have cert : (RingLigandReflection.certify? molecule pairs).isSome = true := by decide
  obtain ⟨w,_⟩ := Option.isSome_iff_exists.mp cert
  refine ⟨w.down,by decide,by decide,?_⟩
  intro g
  have x : readback? g (near.map reflection) = (readback? g near).map RS.swap := by
    rw [show near.map reflection = near.map (swapAtom 7 11) by decide]
    exact readback_swapAtom g 7 11 (by decide) near (by decide) rfl (by decide) (by decide)
  have y : readback? g (far.map reflection) = (readback? g far).map RS.swap := by
    rw [show far.map reflection = far.map (swapAtom 8 10) by decide]
    exact readback_swapAtom g 8 10 (by decide) far (by decide) rfl (by decide) (by decide)
  exact ⟨x,y,by rw [x,y,simultaneous]⟩

/-- For two nondegenerate local frames, the surviving relative sign is a
complete invariant of the identity and this actual molecular reflection. -/
theorem same_orbit (g g' : Geometry) {a b x y}
    (ha : readback? g near = some a) (hb : readback? g far = some b)
    (hx : readback? g' near = some x) (hy : readback? g' far = some y) :
    (a == b) = (x == y) ↔
      (readback? g' near = readback? g near ∧ readback? g' far = readback? g far) ∨
      (readback? g' near = readback? g (near.map reflection) ∧
       readback? g' far = readback? g (far.map reflection)) := by
  obtain ⟨one,two,_⟩ := two_centers.2.2.2 g
  rw [one,two,ha,hb,hx,hy]
  cases a <;> cases b <;> cases x <;> cases y <;> decide

private def side : RingCyclicPendant.SideRing := ⟨6,9,7,11,8,10,19,12,24⟩

/-- The surviving bit is precisely the relative entry reading already
used by the engine for a distal methyl in a side ring. -/
theorem entry_reading (g : Geometry) :
    (side.entrySense? g 2).map (· == RS.R) = sameHand (readback? g near) (readback? g far) := by
  change ((readback? g near).bind fun a => (readback? g far).bind fun b =>
    some (if b == RS.R then a else a.swap)).map _ = _
  rcases x : readback? g near with _|⟨_|_⟩ <;> rcases y : readback? g far with _|⟨_|_⟩ <;> rfl

/-- Place the six ring carbons in the plane and vary only the face of the
second substituent and its opposite hydrogen. -/
private def geometry (sameFace : Bool) : Geometry := fun i =>
  let z : ℚ := if sameFace then 1 else -1
  match i with
  | 2 => some ⟨4,0,1⟩
  | 19 => some ⟨4,0,-1⟩
  | 6 => some ⟨3,0,0⟩
  | 7 => some ⟨2,1,0⟩
  | 8 => some ⟨-2,1,0⟩
  | 9 => some ⟨-3,0,0⟩
  | 10 => some ⟨-2,-1,0⟩
  | 11 => some ⟨2,-1,0⟩
  | 12 => some ⟨-4,0,z⟩
  | 24 => some ⟨-4,0,-z⟩
  | _ => none

theorem faces_distinguished (sameFace : Bool) :
    sameHand (readback? (geometry sameFace) near) (readback? (geometry sameFace) far) = some (!sameFace) := by
  cases sameFace <;> norm_num [sameHand,readback?,geometry,near,far,List.mapM_cons,List.mapM_nil,
    descriptorOfPriorityOrderedPoints?,descriptorOfOrientedVolume?,CartesianPoint3.orientedVolume]
  all_goals decide

end CycloalkylRelativeControl
assert_kernel_only CycloalkylRelativeControl.cyclopropyl_reflection
assert_kernel_only CycloalkylRelativeControl.two_centers
assert_kernel_only CycloalkylRelativeControl.same_orbit
assert_kernel_only CycloalkylRelativeControl.entry_reading
assert_kernel_only CycloalkylRelativeControl.faces_distinguished

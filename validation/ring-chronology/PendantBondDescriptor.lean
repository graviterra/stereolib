import PendantDonorTransfer
import TetraStereo.Engine.PublicAPI

/-! Replay the previous molecular witnesses against the public whole-bond
reader. The fixture module is built from PendantDonorTransfer.lean. -/
namespace PendantBondDescriptor
open TetraStereo.OneCenter TetraStereo.Engine
open PendantDonorTransfer (Fork molecule)

open RingMonoalkeneCopyAudit RingAlkeneAuxiliary
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit
open private PendantDonorTransfer.admitted from PendantDonorTransfer

private def chargedFrame (incomingFirst : Bool) : SharedHandFrame :=
  ⟨⟨0,1,4,6,14,15⟩,2,3,
    if incomingFirst then [5,8,7,16] else [8,5,7,16],
    if incomingFirst then [7,8,5,16] else [8,7,5,16]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24000000 in
theorem charged_plans (fluoro : Bool) :
    plans? (molecule .cation fluoro) 0 1 =
      some ⟨some (.shared (chargedFrame true)),some (.shared (chargedFrame fluoro))⟩ := by
  have ok : supported (molecule .cation fluoro) 0 1 = true := by
    unfold supported
    rw [PendantDonorTransfer.admitted]
    cases fluoro <;> decide +kernel
  have compiled (once : Bool) : compile? (molecule .cation fluoro) 0 1 once =
      some (.shared (chargedFrame (fluoro || !once))) := by
    cases fluoro <;> cases once <;> decide +kernel
  change (do
    guard (supported (molecule .cation fluoro) 0 1)
    pure (Plans.mk (compile? (molecule .cation fluoro) 0 1 false)
      (compile? (molecule .cation fluoro) 0 1 true))) = _
  simp [ok,compiled]

open private supportedBy from TetraStereo.Engine.RingAlkeneConfiguration

/-- On every coordinate assignment of the two charged graphs, the public
reader gives the measured shared frame in the fluoro case and declines
the copy-sensitive methyl case. -/
theorem charged_public (fluoro : Bool) (g : SpatialConfiguration)
    (size : g.positions.length = (molecule .cation fluoro).atomCount) :
    ringAlkeneStereoFromRaw? (molecule .cation fluoro) g 0 1 =
      if fluoro then (chargedFrame true).outcome? (fun k => g.positions[k]?) else none := by
  let m := molecule .cation fluoro
  have off : RingAlkeneConfiguration.supportedWithIsotopes m = false := by
    unfold m RingAlkeneConfiguration.supportedWithIsotopes supportedBy
    rw [PendantDonorTransfer.admitted]
    cases fluoro <;> decide +kernel
  have old : RingAlkeneAuxiliary.stereoFromRaw? m g 0 1 = none := by
    change g.positions.length = m.atomCount at size
    simp [RingAlkeneAuxiliary.stereoFromRaw?,size,bondPlan?,fromReadings?,off,guard]
  have got := charged_plans fluoro
  change RingMonoalkeneCopyAudit.stereoFromRaw? m g 0 1 = _
  change plans? m 0 1 = _ at got
  change g.positions.length = m.atomCount at size
  simp only [RingMonoalkeneCopyAudit.stereoFromRaw?,old,Option.orElse_none,size,beq_self_eq_true,got]
  cases fluoro <;> rfl

private def pendant (f : Fork) := if f == .neutral then 16 else 14

/-- Exact test coordinates for orientation predicates. The unspecified sites
are placed on a moment curve to provide distinct noncoplanar reference points. -/
private def point (f : Fork) (i : Nat) : CartesianPoint3 :=
  let x := pendant f
  if i == 0 then ⟨0,0,0⟩ else if i == 1 then ⟨3,0,0⟩ else
  if i == 2 then ⟨-3,0,3/4⟩ else
  if i == 3 then ⟨-6,0,if f == .cation then 3 else 13/4⟩ else
  if i == 4 then ⟨-1,1,0⟩ else if i == 6 then ⟨-1,-1,0⟩ else
  if i == x then ⟨4,1,0⟩ else if i == x+1 then ⟨4,-1,0⟩ else
  if i == 5 then ⟨-2,1,1⟩ else if i == 7 then ⟨-2,-1,1⟩ else
  if i == 8 then ⟨-4,0,2⟩ else if i == x+2 then ⟨-4,0,-1⟩ else
  if i == 9 then ⟨-5,0,3⟩ else if i == 10 then ⟨-7,1,3⟩ else
  if i == 12 then ⟨-7,-1,3⟩ else if f == .neutral && i == 14 then ⟨-6,0,4⟩ else
  let t : ℚ := i+5
  ⟨t,t*t,t*t*t⟩

private def swapped (a b i : Nat) := if i == a then b else if i == b then a else i

private def geometry (m : RawMolecule) (f : Fork) (reflect invertFork invertFace : Bool) :
    SpatialConfiguration :=
  ⟨(List.range m.atomCount).map fun i =>
    let j := if invertFork then swapped 10 12 i else i
    let k := if invertFace then swapped (pendant f) (pendant f+1) j else j
    let p := point f k
    if reflect then p.reflectX else p⟩

private def predicted (f : Fork) (fluoro once reflect invertFork invertFace : Bool) : StereoOutcome :=
  match f with
  | .neutral =>
    let z := xor (fluoro && !once) (xor invertFork invertFace)
    .alkene (if z then .Z else .E)
  | .cation =>
    let cis := xor (!fluoro && once) (xor reflect invertFace)
    .enantiomorphicDoubleBond (if cis then .seqCis else .seqTrans)

def replay : IO Unit := do
  for f in [Fork.neutral,.cation] do
    for fluoro in [false,true] do
      let m := molecule f fluoro
      let eligible := f == .cation && fluoro
      for (p,q) in [(0,1),(1,0)] do
        let some ps := ringMonoalkeneCopyPlans? m p q | throw (IO.userError "unsupported witness")
        unless ps.shared?.isSome == eligible do throw (IO.userError "unexpected shared-frame certificate")
        for reflect in [false,true] do
          for invertFork in [false,true] do
            for invertFace in [false,true] do
              let g := geometry m f reflect invertFork invertFace
              let (left,right) := ps.read (fun k => g.positions[k]?)
              let outcome := fun once => some (predicted f fluoro once reflect invertFork invertFace)
              let old := RingAlkeneAuxiliary.stereoFromRaw? m g p q
              let prior := if f == .neutral && !fluoro then outcome true else none
              let expected := if eligible then outcome true else prior
              unless left == outcome false && right == outcome true && old == prior &&
                  ringAlkeneStereoFromRaw? m g p q == expected do
                throw (IO.userError s!"{repr f} fluoro {fluoro} {(p,q)} reflect {reflect} invert fork {invertFork} invert face {invertFace}, plans {repr (left,right)}, prior {repr old}")
      IO.println s!"{repr f}, fluoro {fluoro}, 16 presentations verified"
  let m := molecule .cation true
  for z in [Element.Cl,.Br,.I] do
    let analog := {m with atoms := m.atoms.set (pendant .cation) (.aliphatic z)}
    for reflect in [false,true] do
      let g := geometry analog .cation reflect false false
      unless (RingAlkeneAuxiliary.stereoFromRaw? analog g 0 1).isNone &&
          ringAlkeneStereoFromRaw? analog g 0 1 == some (predicted .cation true true reflect false false) do
        throw (IO.userError s!"halogen analog {repr z}")
  IO.println "chloro, bromo and iodo analogs assigned in both mirrors"
  unless (ringMonoalkeneCopyPlans? m 0 4).isNone do throw (IO.userError "single-bond query")
  let isotope := {m with atoms := m.atoms.set 5 {element := .C, isotope? := some 13}}
  unless (ringMonoalkeneCopyPlans? isotope 0 1).isNone do throw (IO.userError "isotopic input")
  let addPi : RawMolecule := {m with bonds := m.bonds.map fun b => if b.source == 4 && b.target == 5 then
    {b with kind := .double} else b}
  unless (ringMonoalkeneCopyPlans? addPi 0 1).isNone do throw (IO.userError "second double bond")
  let g := geometry m .cation false false false
  let flat := {g with positions := g.positions.set 5 (point .cation 7)}
  unless (ringAlkeneStereoFromRaw? m flat 0 1).isNone &&
    (ringAlkeneStereoFromRaw? m ⟨g.positions.tail⟩ 0 1).isNone do throw (IO.userError "invalid donor geometry")

end PendantBondDescriptor
assert_kernel_only PendantBondDescriptor.charged_plans
assert_kernel_only PendantBondDescriptor.charged_public

def main := PendantBondDescriptor.replay

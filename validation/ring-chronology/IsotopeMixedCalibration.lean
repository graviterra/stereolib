import TetraStereo.Engine.RingMixedCalibration
import TransitiveEtherPairs

namespace IsotopeMixedCalibration
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAuxiliaryClosureChoice
open RingMixedPrecedence RingMixedPolicyReport RingMixedPolicySearch RingMixedPolicySearch.Program
open private model geometry from TransitiveEtherPairs
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- Enrich the square's ring-arm methylene in carbon-13. -/
private def labelled : RawMolecule := {model with
  atoms := model.atoms.modify 16 fun a => {a with isotope? := some 13}}

private def square (m : RawMolecule) := hand m geometry 0 [13,14,15] .auxiliary
private def triangle := hand model geometry 0 [3,4] .auxiliary
private def paired := (square model).bind fun a => (square labelled).bind fun b => .done (a,b)

private def signature : Ordering → Option RS × Option RS
  | .lt => (some .S,some .S)
  | .eq => (some .S,some .R)
  | .gt => (some .R,some .R)

private def checkSquare := paired.bind fun obs =>
  Program.ask (2,2) fun o => .done (obs == signature o)
private def checkTriangle := triangle.bind fun obs =>
  Program.ask (1,2) fun o => .done (obs == some (if o = .gt then RS.R else .S))

private def readAt (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric) (p : Policy) :=
  (RingMixedLigandOrder.policyRanks? p m root path metric).bind
    (LocalizedGenericMarkedRecalculation.readback? (fun i => geometry.positions[i]?))

private abbrev actual (m : RawMolecule) (path : List Nat) (p : Policy) := readAt m 0 path .auxiliary p

private def readings (p : Policy) := (actual model [13,14,15] p,actual labelled [13,14,15] p)

private theorem square_check : checkSquare.outcomes = [true] := by decide +kernel
private theorem triangle_check : checkTriangle.outcomes = [true] := by decide +kernel

private theorem always_true (t : Program Bool) (ok : t.outcomes = [true]) (p : Policy) :
    t.run p = true := by
  have hit := (Program.outcomes_exact t (t.run p)).mpr ⟨p,rfl⟩
  simpa only [ok,List.mem_singleton] using hit

theorem square_signature (p : Policy) : readings p = signature (p 2 2) := by
  have h := always_true checkSquare square_check p
  simpa [readings,actual,readAt,checkSquare,paired,square,hand,run_ranks,Program.run] using h

theorem triangle_reading (p : Policy) :
    actual model [3,4] p = some (if p 1 2 = .gt then .R else .S) := by
  have h := always_true checkTriangle triangle_check p
  simpa [actual,readAt,checkTriangle,triangle,hand,run_ranks,Program.run] using h

theorem isotope_switch_iff (p : Policy) :
    readings p = (some .S,some .R) ↔ p 2 2 = .eq := by
  rw [square_signature]
  cases p 2 2 <;> simp [signature]

/-- The square isotope switch alone determines the triangle hand, even
when the policy differs from the numerical rule at other depths. -/
theorem predicts_triangle (p : Policy) [Std.TransCmp (slot p)]
    (switches : readings p = (some .S,some .R)) : actual model [3,4] p = some .R := by
  have tie := (isotope_switch_iff p).mp switches
  have hit := (RingMixedCalibration.anchors_exact [2] 1 2 (p 1 2)).mp
    ⟨p,inferInstance,by simpa using tie,rfl⟩
  have win : p 1 2 = .gt := hit ⟨2,by decide,by decide⟩
  simp [triangle_reading,win]

/-- Reconstruct at the square carbon itself. The two ring directions are
constitutionally tied before enrichment. After labelling they give S. -/
private def freshPair := (hand model geometry 15 [] .construction).bind fun a =>
  (hand labelled geometry 15 [] .construction).bind fun b => .done (a,b)

private theorem fresh_outcome : freshPair.outcomes = [(none,some .S)] := by decide +kernel

theorem primary_pair (p : Policy) (metric : Metric) :
    (readAt model 15 [] metric p,readAt labelled 15 [] metric p) = (none,some .S) := by
  have h := (Program.outcomes_exact freshPair _).mpr ⟨p,rfl⟩
  rw [fresh_outcome] at h
  simp only [List.mem_singleton,freshPair,run_bind,run_feed,hand,run_ranks,Program.run] at h
  cases metric with
  | construction => exact h
  | auxiliary =>
    have same (m : RawMolecule) : RingMixedLigandOrder.under p m 15 [] .auxiliary =
        RingMixedLigandOrder.under p m 15 [] .construction :=
      funext fun a => funext fun b => RingMixedPrimary.policy_root p _ 15 a b
    unfold readAt RingMixedLigandOrder.policyRanks?
    rw [same model,same labelled]
    exact h

private def frame (site : Nat) := Id.run do
  let ids := model.writtenNeighbors site
  let h := LocalizedGenericMarkedRecalculation.readback? (fun i => geometry.positions[i]?) ids
  return s!"{site}:{if h == some RS.R then "R" else if h == some RS.S then "S" else "?"}:{String.intercalate "," (ids.map toString)}"

#eval show IO Unit from do
  for (name,m) in [("baseline",model),("carbon13",labelled)] do
    let atoms := m.atoms.zipIdx.map fun (a,k) => s!"{m.atomZAt k}:{a.charge}:{a.isotope?.getD 0}"
    let edges := m.bonds.map fun b => s!"{b.source}:{b.target}"
    IO.println s!"graph\t{name}\t{String.intercalate "," atoms}\t{String.intercalate "," edges}\t{frame 4}\t{frame 15}"
  for (name,root,path,metric) in [("retained-construction",0,[13,14,15],Metric.construction),
      ("fresh-square",15,[],Metric.construction)] do
    let a := readAt model root path metric numeric
    let b := readAt labelled root path metric numeric
    let expected := if name == "fresh-square" then (none,some RS.S) else (some RS.R,some RS.R)
    unless (a,b) == expected do throw (IO.userError "unexpected metric or fresh-root result")
    IO.println s!"{name} numerical square={repr a} enriched_square={repr b}"
  for (name,p) in [("numerical",numeric),("duplicate-first",copyFirst),("real-first",realFirst)] do
    let tri := actual model [3,4] p
    let base := actual model [13,14,15] p
    let iso := actual labelled [13,14,15] p
    let expected : Option RS × Option RS × Option RS :=
      if name == "numerical" then (some .R,some .S,some .R)
      else if name == "duplicate-first" then (some .R,some .R,some .R)
      else (some .S,some .S,some .S)
    unless (tri,base,iso) == expected do throw (IO.userError "policy calibration mismatch")
    IO.println s!"{name} triangle={repr tri} square={repr base} enriched_square={repr iso}"

end IsotopeMixedCalibration
assert_kernel_only IsotopeMixedCalibration.square_signature
assert_kernel_only IsotopeMixedCalibration.isotope_switch_iff
assert_kernel_only IsotopeMixedCalibration.predicts_triangle
assert_kernel_only IsotopeMixedCalibration.primary_pair

import PartnerMolecularForkDecision

namespace PartnerMolecularForkReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open PartnerRingTopology PartnerPendantPaths
open private comparisonRoot? source children from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private readSide from PartnerComponentTotal

private def partner (n : Nat) (once high remote right : Bool) (v : CanonicalSourceTree) :
    IO (Table × Nat) := do
  let m := molecularGraph n once high
  let some c := RingTwoSidedDonors.follow? (toPartner n remote right) ⟨v,none⟩
    | throw (IO.userError "missing physical partner")
  let some k := readSide m (2*m.atomCount+3) 1 v c.tree | throw (IO.userError "missing partner key")
  let copies := (children c.tree).countP fun t => match (source t).provenance with
    | .multipleBondDuplicate _ => true
    | _ => false
  return (PartnerLocalPrefix.table k,copies)

private def replay : IO Unit := do
  for n in [0,2,7,11] do
    let mut matched := 0
    let mut mismatch := 0
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let some t := comparisonRoot? m 0 | throw (IO.userError "missing root")
        for s in [false,true] do
          let v := projected s t
          for right in [false,true] do
            let (a,ca) ← partner n once high false right v
            let (b,cb) ← partner n once high true right v
            let same := s == once
            let sphere := if same then n+3 else 2
            let gt := if same then high else !s
            let sign := if gt then Ordering.gt else .lt
            unless ca == (if s then 0 else 1) && cb == (if once then 0 else 1) &&
                a.take (sphere-1) == b.take (sphere-1) &&
                compareTable (a.take sphere) (b.take sphere) == sign && compareTable a b == sign do
              throw (IO.userError s!"partner disagreement {reprStr (n,once,high,s,right,ca,cb)}")
            if same then matched := matched+1 else mismatch := mismatch+1
    IO.println s!"ring {2*n+10}, {matched} matched decisions at sphere {n+3}, {mismatch} mismatched decisions at sphere 2, all physical copy counts and complete orders verified"

#eval replay
end PartnerMolecularForkReplay

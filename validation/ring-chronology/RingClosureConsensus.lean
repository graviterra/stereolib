import RingRawClosureAudit

/-! Exactly which constitutional changes permit a geometry-dependent
preferred reading on a ring whose naming policy requires E/Z. -/
namespace RingClosureConsensus
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneSphereAudit RingAlkeneConfiguration RingEndocyclicClosure
open LocalizedGenericMarkedRecalculation (Geometry)

/-- The two mixed root readings separately test history stability at
each end. Under pi suppression two flips can cancel in the final label. -/
def agrees (r : Ranks) (piLeft piRight : Bool) : Bool :=
  r.leftFresh == r.leftEntered && r.rightFresh == r.rightEntered &&
    (r.leftFresh == r.rightFresh) == (piLeft == piRight)

private theorem parity : ∀ l e r f x y c : Bool,
    let k : Ranks := ⟨l,e,r,f⟩
    let a := k.readings c
    (a.independent == a.bothEntered && a.independent == a.firstRoot &&
     a.independent == a.secondRoot && some (descriptor c x y) == some a.independent) = agrees k x y := by
  decide +kernel

def consensus? (s : Audit) : Option Bool := do
  let ranks ← s.rankings?
  let x ← s.noPiLeft.bind strict?
  let y ← s.noPiRight.bind strict?
  guard (agrees ranks x y)
  return ranks.leftFresh == ranks.rightFresh

/-- Omission depends only on naming policy. When E/Z is required,
a measurable face and the graph-only consensus are necessary and sufficient. -/
theorem preferred (s : Audit) (g : Geometry) (p q : Nat) :
    (s.report g p q).preferred? =
      match s.policy with
      | .permanentlyOmit => some .omitted
      | .requireEZ => do
        let cis ← s.frame.cis? g p q
        let same ← consensus? s
        return .assigned (if cis == same then .Z else .E) := by
  cases policy : s.policy with
  | permanentlyOmit => simp [Report.preferred?,Audit.report,policy]
  | requireEZ =>
    cases hc : s.frame.cis? g p q with
    | none => simp [Report.preferred?,Audit.report,policy,hc]
    | some c =>
      cases hr : s.rankings? with
      | none => simp [Report.preferred?,Audit.report,policy,hc,hr,consensus?]
      | some r =>
        cases hl : s.noPiLeft.bind strict? with
        | none => simp [Report.preferred?,Audit.report,policy,hc,hr,hl,consensus?]
        | some l =>
          cases hh : s.noPiRight.bind strict? with
          | none => simp [Report.preferred?,Audit.report,policy,hc,hr,hl,hh,consensus?]
          | some h =>
            have checks := parity r.leftFresh r.leftEntered r.rightFresh r.rightEntered l h c
            change (_ && _ && _ && some (descriptor c l h) == some (r.readings c).independent) = agrees r l h at checks
            simp only [Report.preferred?,Audit.report,policy,hc,hr,hl,hh,consensus?,Option.map_some,
              bind,Option.bind_some,pure]
            rw [checks]
            cases agrees r l h <;> rfl

end RingClosureConsensus
assert_kernel_only RingClosureConsensus.preferred

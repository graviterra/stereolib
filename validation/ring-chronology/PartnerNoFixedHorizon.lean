import PartnerForkOrders

/-! A finite-depth impossibility for the physical partner comparison. -/
namespace PartnerNoFixedHorizon
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open PartnerLocalPrefix PartnerPendantPaths PartnerMolecularForkDecision PartnerRingTopology
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private bound from PartnerRingTopology
open private readSide from PartnerComponentTotal

def Returned (n : Nat) (once high right : Bool) (x y : Table) : Prop :=
  let m := molecularGraph n once high
  ∃ t, comparisonRoot? m 0 = some t ∧ ∃ a b p q,
    let v := projected once t
    RingTwoSidedDonors.follow? (toPartner n false right) ⟨v,none⟩ = some p ∧
    RingTwoSidedDonors.follow? (toPartner n true right) ⟨v,none⟩ = some q ∧
    readSide m (2*m.atomCount+3) 1 v p.tree = some a ∧ readSide m (2*m.atomCount+3) 1 v q.tree = some b ∧
    x = table a ∧ y = table b

private theorem returned (n : Nat) (once high right : Bool) : Returned n once high right
    (PartnerMatchedFork.fork n (if high then 35 else 9) (if high then 9 else 35) (copies once))
    (PartnerMatchedFork.fork n 17 17 (copies once)) := by
  obtain ⟨t,built⟩ := PartnerRootTotal.comparison_root n once high 0 (bound ..)
  obtain ⟨p,a,wp,ra,xa⟩ := partner_key n once high right false once built
  obtain ⟨q,b,wq,rb,yb⟩ := partner_key n once high right true once built
  refine ⟨t,built,a,b,p,q,wp,wq,ra,rb,?_,yb.symm⟩
  cases high <;> exact xa.symm

/-- For each length and each prefix ending before the first unequal sphere,
interchanging F and Br yields identical inputs to a prefix-based comparator
and opposite complete orders. The remote partner even has the same full key. -/
theorem indistinguishable (n depth : Nat) (early : depth ≤ n+2) (once right : Bool) :
    ∃ x y remote, Returned n once false right x remote ∧ Returned n once true right y remote ∧
      x.take depth = y.take depth ∧ compareTable x remote = .lt ∧ compareTable y remote = .gt := by
  have h := PartnerMatchedFork.halogen_placements n (copies once)
  refine ⟨_,_,_,returned n once false right,returned n once true right,?_,?_,h.1.full⟩
  · have eq := congrArg (List.take depth) (h.2.earlier.symm.trans h.1.earlier.symm)
    simpa only [List.take_take,Nat.min_eq_left early] using eq
  · exact PartnerForkOrders.reverse_order h.2.full

/-- No fixed finite horizon works for all rings in this family, even when a
decision procedure sees the remote key in full. -/
theorem no_fixed_horizon (depth : Nat) (decider : Table → Table → Ordering) (once right : Bool) :
    ∃ n high x remote, Returned n once high right x remote ∧ decider (x.take depth) remote ≠ compareTable x remote := by
  obtain ⟨x,y,r,lo,hi,eq,lt,gt⟩ := indistinguishable depth depth (by omega) once right
  by_cases correct : decider (x.take depth) r = compareTable x r
  · exact ⟨depth,true,y,r,hi,by rw [← eq,correct,lt,gt]; decide⟩
  · exact ⟨depth,false,x,r,lo,correct⟩

end PartnerNoFixedHorizon
assert_kernel_only PartnerNoFixedHorizon.indistinguishable
assert_kernel_only PartnerNoFixedHorizon.no_fixed_horizon

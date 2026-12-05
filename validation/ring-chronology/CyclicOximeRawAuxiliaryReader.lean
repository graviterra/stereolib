import CyclicOximeRawAuxiliary

namespace CyclicOximeRawAuxiliaryReader
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary CyclicOximeRawAuxiliary
open CyclicOximeSparseStem CyclicOximeTerminalInventory
open private arm? from CyclicOximeCircuitReader
open private singles from PartnerDonorBranches
open private faceSkeleton? trace? from TetraStereo.Engine.RingMonoalkeneReport

/-- Validate a proposed route using only physical atoms and bonds. -/
def order? (m : RawMolecule) (s : Route) :
    Option (PLift (invariantDonorOrder? m s.imine s.path [(s.imine,s.nitrogen)] = some s.order)) := do
  let outward ← arm? m s.imine (s.a::s.as') s.donor
  let home ← arm? m s.donor (s.b::s.bs) s.imine
  let side ← arm? m s.donor s.stem s.endCarbon
  if ring : ((s.imine :: s.a :: s.as') ++ s.donor :: s.b :: s.bs).Nodup ∧ s.as'.length = s.bs.length ∧
      (s.endCarbon :: s.stem).Nodup ∧ (∀ x ∈ s.endCarbon :: s.stem, x ∉ s.past) ∧ s.hydrogen ∉ s.past then
    if axis : (PartnerDonorBranches.inventory m s.imine).Perm [(s.a,1),(s.opposite,1),(s.nitrogen,2)] ∧
        [s.imine,s.a,s.opposite,s.nitrogen].Nodup ∧ [s.imine,s.a,s.opposite,s.nitrogen].map m.atomZAt = [6,6,6,7] then
      if donor : (PartnerDonorBranches.inventory m s.donor).Perm (singles [s.back,s.b,s.pendant,s.hydrogen]) ∧
          s.donor ∉ [s.back,s.b,s.pendant,s.hydrogen] ∧ m.atomZAt s.donor = 6 ∧
          m.atomZAt s.hydrogen = 1 ∧ PartnerDonorBranches.inventory m s.hydrogen = [(s.donor,1)] then
        if tip : (PartnerDonorBranches.inventory m s.endCarbon).Perm (singles (s.beforeEnd :: s.tipChildren)) ∧
            s.endCarbon ∉ s.beforeEnd :: s.tipChildren ∧ (s.tipChildren.map m.atomZAt).Perm s.tip.labels then
          if ready : m.localizedMancudeEdges = [] ∧ m.stereochemicalAdmissible? = true ∧ s.imine < m.atomCount ∧
              m.bondOrder s.imine s.nitrogen = 2 ∧ s.path.length ≤ m.atomCount ∧
              (m.writtenNeighbors s.donor).Perm [s.pendant,s.back,s.b,s.hydrogen] ∧
              RingSilentPair.Neighbors m s.donor (m.writtenNeighbors s.donor) then
            return ⟨by
              rcases ring with ⟨simple,eq,stemSimple,free,freeH⟩
              rcases axis with ⟨ib,ids,iz⟩
              rcases donor with ⟨db,noSelf,carbon,hz,leaf⟩
              rcases tip with ⟨tb,ts,tz⟩
              rcases ready with ⟨iso,adm,bound,dbl,len,ns,phys⟩
              exact raw_order ⟨outward.down,home.down,side.down,simple,eq,stemSimple,List.disjoint_left.mpr free,freeH,ib,ids,iz,db,noSelf,
                carbon,hz,leaf,tb,ts,tz⟩ iso (m.stereochemicalAdmissible?_eq_true_iff.mp adm) bound dbl len ns phys⟩
          else none
        else none
      else none
    else none
  else none

/-- Recover the two arms and stop reading the side chain at the first
nonmethylene carbon. The rest of the graph may contain further rings. -/
def fromBonds? (m : RawMolecule) (i n : Nat) (reverse : Bool) :
    Option {s : Route // s.imine = i ∧ s.nitrogen = n ∧
      invariantDonorOrder? m i s.path [(i,n)] = some s.order} := do
  let (face,_) ← faceSkeleton? m i n
  let (out,_) ← trace? m m.atomCount i (if reverse then face.nearB else face.nearA)
  let (other,_) ← trace? m m.atomCount i (if reverse then face.nearA else face.nearB)
  let a::as' := out | none
  let b::bs := other.reverse | none
  let (stem,last) ← trace? m m.atomCount face.center face.alkyl
  let prev := stem.foldl (fun _ a => a) face.center
  let ys := (m.writtenNeighbors last).erase prev
  let zs := ys.map m.atomZAt
  let tip ← [Tip.methyl,.methine,.quaternary].find? (fun t => decide (zs.Perm t.labels))
  let s : Route := ⟨i,n,face.center,a,as',b,bs,face.hydrogen,stem,last,ys,tip⟩
  let ok ← order? m s
  return ⟨s,rfl,rfl,ok.down⟩

end CyclicOximeRawAuxiliaryReader
assert_kernel_only CyclicOximeRawAuxiliaryReader.fromBonds?

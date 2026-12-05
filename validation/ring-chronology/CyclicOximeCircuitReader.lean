import CyclicOximeCircuitPriority

namespace CyclicOximeCircuitReader
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingReturnItinerary CyclicOximeCircuitBonds
open RingAlkeneAuxiliary
open private singles from PartnerDonorBranches
open private faceSkeleton? trace? from TetraStereo.Engine.RingMonoalkeneReport

private def arm? (m : RawMolecule) (prev : Nat) : (xs : List Nat) → (last : Nat) → Option (PLift (Arm m prev xs last))
  | [],last => if h : m.atomZAt last = 6 then some ⟨.stop h⟩ else none
  | a::xs,last => do
    let [h,j] := (m.writtenNeighbors a).filter (fun w => m.atomZAt w == 1) | none
    let rest ← arm? m a xs last
    if ok : m.atomZAt a = 6 ∧ m.atomZAt h = 1 ∧ m.atomZAt j = 1 ∧ a ∉ [prev,xs.headD last,h,j] ∧
        (PartnerDonorBranches.inventory m a).Perm (singles [prev,xs.headD last,h,j]) ∧
        PartnerDonorBranches.inventory m h = [(a,1)] ∧ PartnerDonorBranches.inventory m j = [(a,1)] then
      return ⟨.step ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2.1 ok.2.2.2.2.2.2 rest.down⟩
    else none

def ring? (m : RawMolecule) (d i u : Nat) (us : List Nat) (v : Nat) (vs : List Nat) (o l h n : Nat) :
    Option (PLift (Ring m d i u us v vs o l h n)) := do
  let a ← arm? m d (u::us) i
  let b ← arm? m i (v::vs) d
  if ok : d < m.atomCount ∧ m.stereochemicalAdmissible? = true ∧ ((d::u::us) ++ i::v::vs).Nodup ∧
      us.length = vs.length ∧ (PartnerDonorBranches.inventory m d).Perm (singles [u,o,l,h]) ∧
      [d,u,o,l,h].Nodup ∧ [d,u,o,l,h].map m.atomZAt = [6,6,6,6,1] ∧
      (PartnerDonorBranches.inventory m i).Perm [(previous u us,1),(v,1),(n,2)] ∧
      [i,previous u us,v,n].Nodup ∧ m.atomZAt n = 7 then
    return ⟨⟨ok.1,m.stereochemicalAdmissible?_eq_true_iff.mp ok.2.1,a.down,b.down,ok.2.2.1,ok.2.2.2.1,
      ok.2.2.2.2.1,ok.2.2.2.2.2.1,ok.2.2.2.2.2.2.1,ok.2.2.2.2.2.2.2.1,ok.2.2.2.2.2.2.2.2.1,
      ok.2.2.2.2.2.2.2.2.2⟩⟩
  else none

structure Return where
  donor : Nat
  path : List Nat
  incoming : Nat
  outgoing : Nat
  deriving Repr, DecidableEq

/-- Only the physical C=N endpoints and choice of arm are supplied. The
certificate justifies the production comparator without evaluating it. -/
def fromBonds? (m : RawMolecule) (i n : Nat) (reverse : Bool) :
    Option {r : Return // coreRayComparison? m r.donor r.path r.incoming r.outgoing [] [] = some .gt} := do
  let (f,_) ← faceSkeleton? m i n
  let (one,_) ← trace? m m.atomCount i (if reverse then f.nearB else f.nearA)
  let (two,_) ← trace? m m.atomCount i (if reverse then f.nearA else f.nearB)
  let u::us := one.reverse | none
  let v::vs := two | none
  let s ← ring? m f.center i u us v vs (if reverse then f.armA else f.armB) f.alkyl f.hydrogen n
  if ready : (m.atoms.all fun a => a.charge == 0) = true ∧
      (m.bonds.all fun b => decide (b.kind = .single ∨ (b.source = i ∧ b.target = n) ∨
        (b.source = n ∧ b.target = i))) = true then
    have neutral : ∀ id a, m.atomAt? id = some a → a.charge = 0 := by
      intro id a hit
      exact beq_iff_eq.mp (List.all_eq_true.mp ready.1 a (listGet?_eq_some_implies_mem _ _ _ hit))
    have axis := fun b hb => of_decide_eq_true (List.all_eq_true.mp ready.2 b hb)
    return ⟨⟨f.center,(u::us)++[i],previous u us,v⟩,(CyclicOximeCircuitPriority.raw_priority s.down neutral axis).1⟩
  else none

end CyclicOximeCircuitReader
assert_kernel_only CyclicOximeCircuitReader.fromBonds?

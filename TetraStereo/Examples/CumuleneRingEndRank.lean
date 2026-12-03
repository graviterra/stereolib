import TetraStereo.Examples.CumuleneRingPerception
import TetraStereo.Examples.CumuleneRingSortedTrees
import TetraStereo.Examples.CumuleneRingDonorCensus
import TetraStereo.Engine.RingOccurrenceHandParity

/-! The far terminal's carbon and hydrogen are distinguished at the first
sphere of the actual complete branch keys. Only the ring-end rank can depend
on which interior copies are retained. -/
namespace TetraStereo.Examples.CumuleneRingFamily
open OneCenter Engine RawMolecule
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private RawTrees.compile from TetraStereo.Examples.CumuleneRingSortedTrees
open private RawTrees.neighbors RawTrees.ray_order from TetraStereo.Examples.CumuleneRingAdmission
open private RawTrees.row RawTrees.donor_row RawTrees.far_row RawTrees.terminal_row from TetraStereo.Examples.CumuleneRingRawTrees
open private start r carbonCount far_elements from TetraStereo.Examples.CumuleneRingFamily
open private RingAlkeneAuxiliary.exterior? RingAlkeneAuxiliary.constitution? RingAlkeneAuxiliary.orderSides
  RingAlkeneAuxiliary.planWithCore? RingAlkeneAuxiliary.EdgeReader RingAlkeneAuxiliary.EndPlan RingAlkeneAuxiliary.EndPlan.selection
  from TetraStereo.Engine.RingAlkeneAuxiliary

set_option autoImplicit false

private theorem root_first (m : RawMolecule) (p a : Nat) (complete : Bool)
    (observe : CanonicalBranchNode → Option Nat) (key : CanonicalBranchKey)
    (read : m.canonicalRootKeyAuthoritativeWithRule1b? observe (canonicalRoot p a) complete = some key) :
    key.rule1a = [[([],⟨m.atomZAt a,1⟩)]] := by
  have z : m.canonicalRule1aLabelAuthoritative? (canonicalRoot p a) = some ⟨m.atomZAt a,1⟩ := rfl
  cases label : observe (canonicalRoot p a) <;>
    simp [canonicalRootKeyAuthoritativeWithRule1b?,z,label] at read
  subst key
  rfl

private theorem compiled_first (m : RawMolecule) (p a d : Nat)
    (observe : CanonicalBranchNode → Option Nat) (key : CanonicalBranchKey)
    (read : m.buildCanonicalBranchKeyAuthoritativeWithRule1b observe d (canonicalRoot p a) = some key) :
    ∃ tail, key.rule1a = [([],⟨m.atomZAt a,1⟩)] :: tail := by
  have leaf {c : Bool} (h : m.canonicalRootKeyAuthoritativeWithRule1b? observe (canonicalRoot p a) c = some key) :
      ∃ tail, key.rule1a = [([],⟨m.atomZAt a,1⟩)] :: tail := ⟨[],root_first m p a c observe key h⟩
  cases d with
  | zero => exact leaf read
  | succ d =>
    unfold buildCanonicalBranchKeyAuthoritativeWithRule1b at read
    split at read
    · exact leaf read
    · dsimp only at read
      split at read
      · contradiction
      · obtain ⟨ks,_,rest⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨ss,_,rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨root,hroot,out⟩ := Option.bind_eq_some_iff.mp rest
        cases out
        exact ⟨mergeCanonicalAtomicChildren ss,by simp [assembleCanonicalBranchKey,root_first _ _ _ _ _ _ hroot]⟩

/-- Every physical ligand of the family has a complete production key with its
actual atomic number in the first singleton sphere. -/
theorem physical_ligand_key (k p a : Nat) (hp : p < (molecule k).atomCount)
    (bond : 0 < (molecule k).bondOrder p a) :
    ∃ key, RingMonoalkeneReport.key? (molecule k) p a = some key ∧ key.complete ∧
      ∃ tail, key.rule1a = [([],⟨(molecule k).atomZAt a,1⟩)] :: tail := by
  have ne : a ≠ p := by rintro rfl; simp [RawMolecule.bondOrder] at bond
  have member := AuthoritativeCIPRule6Scheduler.canonicalRoot_mem_canonicalChildren_of_bondOrder_pos _ p a ne bond
  obtain ⟨key,built,ok⟩ := RawTrees.compile k p ((molecule k).atomCount+1) hp (canonicalRoot p a)
    (.child .root member) (by simp [canonicalRoot]; omega)
  exact ⟨key,by simp [RingMonoalkeneReport.key?,built,ok],ok,compiled_first _ _ _ _ _ _ built⟩

private theorem first_wins (left right : CanonicalBranchKey) (x y : Nat) (higher : y < x)
    (hx : ∃ t, left.rule1a = [([],⟨x,1⟩)] :: t) (hy : ∃ t, right.rule1a = [([],⟨y,1⟩)] :: t) :
    compareCanonicalBranchKeys left right = .gt := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨r,hr⟩ := hy
  have z : compareCIPAtomicLabel ⟨x,1⟩ ⟨y,1⟩ = .gt := by
    simpa [compareCIPAtomicLabel,CIPAtomicLabel.effectiveDenominator] using (compare_gt_iff_gt.mpr higher)
  simp [compareCanonicalBranchKeys,compareLex,Ordering.byKey,hl,hr,compareSparseCanonicalLayers,
    compareSparseCanonicalLayer,compareSparseCanonicalEntry,List.compareLex,compareCanonicalPath,flip,z]

/-- On any two incident real ligands of this family, a strict atomic-number difference
already decides the complete constitutional comparison. -/
theorem heavier_ligand (k p a b : Nat) (hp : p < (molecule k).atomCount)
    (ha : 0 < (molecule k).bondOrder p a) (hb : 0 < (molecule k).bondOrder p b)
    (higher : (molecule k).atomZAt b < (molecule k).atomZAt a) :
    RingAlkeneAuxiliary.constitution? (molecule k) p a b = some .gt := by
  obtain ⟨x,readX,_,hx⟩ := physical_ligand_key _ _ _ hp ha
  obtain ⟨y,readY,_,hy⟩ := physical_ligand_key _ _ _ hp hb
  simp [RingAlkeneAuxiliary.constitution?,readX,readY,first_wins x y _ _ higher hx hy]

/-- No copy convention or donor observer can change the far terminal's ranking. -/
theorem far_rank (k : Nat) (edge : RingAlkeneAuxiliary.EdgeReader)
    (project : CanonicalSourceTree → CanonicalSourceTree) :
    RingAlkeneAuxiliary.planWithCore? (molecule k) edge project (far k) (k+1) =
      some (RingAlkeneAuxiliary.EndPlan.ranked (far k+1) (carbonCount k)) := by
  have exterior : RingAlkeneAuxiliary.exterior? (molecule k) (far k) (k+1) =
      some (far k+1,carbonCount k) := by
    unfold RingAlkeneAuxiliary.exterior?
    rw [RawTrees.neighbors,RawTrees.far_row]
    simp [far]
  have ⟨carbon,hydrogen⟩ := Prod.mk.inj (far_elements k)
  have edgeC := RawTrees.ray_order k (far k) (far k+1) .single (by simp [RawTrees.far_row])
  have edgeH := RawTrees.ray_order k (far k) (carbonCount k) .single (by simp [RawTrees.far_row])
  have win := heavier_ligand k (far k) (far k+1) (carbonCount k)
    (by rw [atom_count]; unfold far; omega) (by rw [edgeC]; decide) (by rw [edgeH]; decide)
    (by rw [carbon,hydrogen]; decide)
  simp [RingAlkeneAuxiliary.planWithCore?,exterior,win,RingAlkeneAuxiliary.orderSides]

private abbrev geom (k : Nat) := fun v : Nat => (geometry k (molecule k)).positions[v]?

/-- Rank the two ring rays by the same occurrence projection used by the public reader. -/
def ringEnd? (k : Nat) (s : RingCoreCopies.Edges) := do
  let project := RingCoreCopies.project (RingCoreCopies.joins (axisBonds k))
    (RingCoreCopies.joins ((0,1)::s++[(k+1,k+2)]))
  return RingAlkeneAuxiliary.EndPlan.selection (← RingAlkeneAuxiliary.planWithCore? (molecule k)
    (fun _ _ _ => some none) project 0 1)


theorem only_ring_end (k : Nat) (s : RingCoreCopies.Edges) (valid : s.Sublist (interior k)) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) (geometry k (molecule k)) 0 (far k) s =
      (do let near ← ringEnd? k s
          RingAlkeneAuxiliary.descriptorOfCumuleneEnds? (geom k) (k%2 == 1) 0 (far k) near
            (far k+1,carbonCount k,.ranked)) := by
  rw [molecular_end_ranks _ _ valid]
  simp [far_rank,ringEnd?,Option.bind_assoc]
  rfl


private theorem near_exterior (k : Nat) : RingAlkeneAuxiliary.exterior? (molecule k) 0 1 =
    some (start k 0,start k 1) := by
  unfold RingAlkeneAuxiliary.exterior?
  rw [RawTrees.neighbors,RawTrees.terminal_row]
  rfl

private def SamePair (a b x y : Nat) := (x=a ∧ y=b) ∨ (x=b ∧ y=a)

private theorem ordered_pair (a b x y : Nat) (o : Ordering)
    (h : RingAlkeneAuxiliary.orderSides a b o = some (x,y)) : SamePair a b x y := by
  cases o <;> simp_all [RingAlkeneAuxiliary.orderSides,SamePair]

private theorem selected_pair (m : RawMolecule) (edge : RingAlkeneAuxiliary.EdgeReader)
    (project : CanonicalSourceTree → CanonicalSourceTree) (p q a b : Nat)
    (ext : RingAlkeneAuxiliary.exterior? m p q = some (a,b))
    (plan : RingAlkeneAuxiliary.EndPlan) (read : RingAlkeneAuxiliary.planWithCore? m edge project p q = some plan) :
    SamePair a b (RingAlkeneAuxiliary.EndPlan.selection plan).1 (RingAlkeneAuxiliary.EndPlan.selection plan).2.1 := by
  simp only [RingAlkeneAuxiliary.planWithCore?,ext,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at read
  repeat' first
    | (injection read with eq; subst plan
       first | exact Or.inl ⟨rfl,rfl⟩ | apply ordered_pair; assumption)
    | (guard_hyp read : Option.bind _ _ = some _
       obtain ⟨value,found,read⟩ := Option.bind_eq_some_iff.mp read)
    | split at read


open private observed observed_eq referenceIds referencePoint from TetraStereo.Examples.CumuleneRingFamily
open private RingMonoalkeneReport.Exocyclic.side? from TetraStereo.Engine.RingMonoalkeneReport

private def ray (k : Nat) (second : Bool) := if second then start k 1 else start k 0

/-- The four side products and the four axial hand checks use these same six physical coordinates. -/
private theorem coordinates (k : Nat) :
    let ref := referencePoint (k%2 == 1)
    geom k 0 = some (ref 4) ∧ geom k (far k) = some (ref 5) ∧
    geom k (start k 0) = some (ref 6) ∧ geom k (start k 1) = some (ref 7) ∧
    geom k (far k+1) = some (ref 8) ∧ geom k (carbonCount k) = some (ref 9) :=
  ⟨congrFun (observed_eq k) 4,congrFun (observed_eq k) 5,congrFun (observed_eq k) 6,
   congrFun (observed_eq k) 7,congrFun (observed_eq k) 8,congrFun (observed_eq k) 9⟩

private theorem planar_sign (k : Nat) (swapped : Bool) (planar : (k%2 == 1) = true) :
    RingMonoalkeneReport.Exocyclic.cisArm? (geom k) 0 (far k) (ray k swapped) (ray k (!swapped))
      (far k+1) (carbonCount k) = some (!swapped) := by
  obtain ⟨p,q,a,b,x,y⟩ := coordinates k
  cases swapped <;>
    simp only [ray,Bool.not_true,Bool.not_false,if_true,if_false,Bool.false_eq_true,
      RingMonoalkeneReport.Exocyclic.cisArm?,RingMonoalkeneReport.Exocyclic.side?,List.mapM_cons,List.mapM_nil,
      p,q,a,b,x,y,planar] <;> decide +kernel

private theorem axial_sign (k : Nat) (swapped : Bool) (axial : (k%2 == 1) = false) :
    RingCoreCopies.axial? (geom k) 0 (far k) (ray k swapped) (ray k (!swapped)) (far k+1) (carbonCount k) =
      some (if swapped then AxialDescriptor.Ra else .Sa) := by
  obtain ⟨p,q,a,b,x,y⟩ := coordinates k
  cases swapped <;> simp only [ray,Bool.not_true,Bool.not_false,if_true,if_false,Bool.false_eq_true,
    RingCoreCopies.axial?,p,q,a,b,x,y,axial] <;> decide +kernel

/-- Both bits use the first physical ring arm as their reference. The mirror
bit determines whether inversion exchanges the winning two ligands. -/
def descriptorOfRingWins (planar direct reflected : Bool) : BlueBookP91.Descriptor :=
  if direct != reflected then
    if planar then (if direct then .seqCis else .seqTrans)
    else if direct then .lowercaseP else .lowercaseM
  else if planar then (if direct then .capitalZ else .capitalE)
  else if direct then .capitalP else .capitalM

private theorem geometry_bits (k : Nat) (swapped : Bool) (e : RingAlkeneDonors.End) :
    RingAlkeneAuxiliary.descriptorOfCumuleneEnds? (geom k) (k%2 == 1) 0 (far k)
      (ray k swapped,ray k (!swapped),e) (far k+1,carbonCount k,.ranked) = (do
        let direct ← e.first? (geom k)
        let reflected ← e.first? (LocalizedGenericMarkedRecalculation.mirror (geom k))
        return descriptorOfRingWins (k%2 == 1) (direct != swapped) (reflected != swapped)) := by
  have ranked (g : LocalizedGenericMarkedRecalculation.Geometry) :
      RingAlkeneDonors.End.ranked.first? g = some true := rfl
  cases direct : e.first? (geom k) with
  | none => simp [RingAlkeneAuxiliary.descriptorOfCumuleneEnds?,direct]
  | some d =>
    cases mirrorRead : e.first? (LocalizedGenericMarkedRecalculation.mirror (geom k)) with
    | none => simp [RingAlkeneAuxiliary.descriptorOfCumuleneEnds?,direct,mirrorRead,ranked]
    | some r =>
      cases par : k%2 == 1 with
      | false =>
        have first := axial_sign k false par
        have second := axial_sign k true par
        simp only [Bool.not_true,Bool.not_false] at first second
        cases d <;> cases r <;> cases swapped <;>
          simp [RingAlkeneAuxiliary.descriptorOfCumuleneEnds?,direct,mirrorRead,ranked,descriptorOfRingWins,
            first,second]
      | true =>
        have first := planar_sign k false par
        have second := planar_sign k true par
        simp only [Bool.not_true,Bool.not_false] at first second
        cases d <;> cases r <;> cases swapped <;>
          simp [RingAlkeneAuxiliary.descriptorOfCumuleneEnds?,direct,mirrorRead,ranked,descriptorOfRingWins,
            first,second]

private theorem ring_pair (k : Nat) (s : RingCoreCopies.Edges) (a b : Nat) (e : RingAlkeneDonors.End)
    (read : ringEnd? k s = some (a,b,e)) :
    ∃ swapped, a = ray k swapped ∧ b = ray k (!swapped) := by
  simp only [ringEnd?,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at read
  obtain ⟨plan,found,h⟩ := read
  have rays := selected_pair _ _ _ _ _ _ _ (near_exterior k) plan found
  rw [h] at rays
  rcases rays with orig | rev
  · exact ⟨false,orig⟩
  · exact ⟨true,rev⟩




def ringWins? (k : Nat) (s : RingCoreCopies.Edges) : Option (Bool × Bool) := do
  let (a,_,endRank) ← ringEnd? k s
  let swapped := a == start k 1
  let direct ← endRank.first? (geom k)
  let reflected ← endRank.first? (LocalizedGenericMarkedRecalculation.mirror (geom k))
  return (direct != swapped,reflected != swapped)

/-- All copy-dependent information used by the public descriptor is carried by two near-end bits. -/
theorem public_bits (k : Nat) (s : RingCoreCopies.Edges) (valid : s.Sublist (interior k)) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) (geometry k (molecule k)) 0 (far k) s =
      (ringWins? k s).map (fun (d,m) => descriptorOfRingWins (k%2 == 1) d m) := by
  rw [only_ring_end _ _ valid]
  unfold ringWins?
  cases h : ringEnd? k s with
  | none => rfl
  | some near =>
    obtain ⟨a,b,e⟩ := near
    obtain ⟨rev,rfl,rfl⟩ := ring_pair _ _ _ _ _ h
    have flag : (ray k rev == start k 1) = rev := by cases rev <;> simp [ray,start,r]
    simp only [Option.bind_eq_bind,Option.bind_some,geometry_bits,flag]
    cases e.first? (geom k) <;> cases e.first? (LocalizedGenericMarkedRecalculation.mirror (geom k)) <;> rfl

/-- Exact remaining obligation for the symbolic prediction. The two winners must be
opposite, and the direct winner is the first physical arm exactly on the fully suppressed mask. -/
theorem expected_iff_ring_wins (k : Nat) (s : RingCoreCopies.Edges) (valid : s.Sublist (interior k)) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) (geometry k (molecule k)) 0 (far k) s =
        some (expected k (s == interior k)) ↔
      ringWins? k s = some (s == interior k, !(s == interior k)) := by
  rw [public_bits _ _ valid]
  cases ringWins? k s with
  | none => simp
  | some bits =>
    obtain ⟨d,m⟩ := bits
    unfold expected
    cases k % 2 == 1 <;> cases s == interior k <;> cases d <;> cases m <;> decide +kernel




theorem shared_expected_iff (k : Nat) (s : RingCoreCopies.Edges) (valid : s.Sublist (interior k))
    (a b : Nat) (x y : List Nat) (shared : ringEnd? k s = some (a,b,.hands x y)) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) (geometry k (molecule k)) 0 (far k) s =
        some (expected k (s == interior k)) ↔
      let firstWins := (s == interior k) != (a == start k 1)
      LocalizedGenericMarkedRecalculation.readback? (geom k) x = some (if firstWins then .R else .S) ∧
      LocalizedGenericMarkedRecalculation.readback? (geom k) y = some (if firstWins then .S else .R) := by
  rw [expected_iff_ring_wins _ _ valid]
  simp only [ringWins?,shared,Option.bind_eq_bind,Option.bind_some,RingAlkeneDonors.End.first?,
    LocalizedGenericMarkedRecalculation.readback_mirror]
  cases LocalizedGenericMarkedRecalculation.readback? (geom k) x with
  | none => simp
  | some u =>
    cases LocalizedGenericMarkedRecalculation.readback? (geom k) y with
    | none => simp
    | some v =>
      cases u <;> cases v <;> cases (s == interior k) <;> cases (a == start k 1) <;> decide +kernel

open private RingOccurrenceHandParity.relative_readback from TetraStereo.Engine.RingOccurrenceHandParity

private theorem donor_frame (k : Nat) : (molecule k).writtenNeighbors (sharedDonor k) =
    [start k 1-1,start k 2-1,start k 2,carbonCount k+1] := by
  rw [RawTrees.neighbors,RawTrees.donor_row]; rfl

/-- In the generated coordinates, an even permutation of the four written donor
neighbours reads R and an odd permutation reads S, at every subdivision order. -/
theorem donor_hand (k : Nat) (xs : List Nat) (physical : ((molecule k).writtenNeighbors (sharedDonor k)).Perm xs) :
    LocalizedGenericMarkedRecalculation.readback? (geom k) xs = some (if permutationIsEven xs then RS.R else .S) := by
  rw [donor_frame] at physical
  have unique : [start k 1-1,start k 2-1,start k 2,carbonCount k+1].Nodup := by
    simp [carbonCount,start,r]; omega
  have even : permutationIsEven [start k 1-1,start k 2-1,start k 2,carbonCount k+1] := by
    simp (disch := omega) [permutationIsEven,inversionCount,List.filter_cons,if_neg,carbonCount,start,r]
  have ref (i : Nat) := congrFun (observed_eq k) i
  have a : geom k (start k 1-1) = some (referencePoint (k%2 == 1) 0) := ref 0
  have b : geom k (start k 2-1) = some (referencePoint (k%2 == 1) 1) := ref 1
  have c : geom k (start k 2) = some (referencePoint (k%2 == 1) 2) := ref 2
  have h : geom k (carbonCount k+1) = some (referencePoint (k%2 == 1) 3) := ref 3
  have base : LocalizedGenericMarkedRecalculation.readback? (geom k)
      [start k 1-1,start k 2-1,start k 2,carbonCount k+1] = some .R := by
    simp only [LocalizedGenericMarkedRecalculation.readback?,List.mapM_cons,List.mapM_nil,a,b,c,h,referencePoint]
    decide +kernel
  rw [RingOccurrenceHandParity.relative_readback _ physical rfl unique,even,base]
  cases permutationIsEven xs <;> rfl

/-- For two shared-donor orders on the physical neighbours, permutation parity
determines the public descriptor, including the refusal when the two hands agree. -/
theorem shared_parity (k : Nat) (s : RingCoreCopies.Edges) (valid : s.Sublist (interior k))
    (a b : Nat) (x y : List Nat) (shared : ringEnd? k s = some (a,b,.hands x y))
    (physicalX : ((molecule k).writtenNeighbors (sharedDonor k)).Perm x)
    (physicalY : ((molecule k).writtenNeighbors (sharedDonor k)).Perm y) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) (geometry k (molecule k)) 0 (far k) s =
      if permutationIsEven x = permutationIsEven y then none
      else some (expected k (permutationIsEven x != (a == start k 1))) := by
  rw [public_bits _ _ valid]
  simp only [ringWins?,shared,Option.bind_eq_bind,Option.bind_some,RingAlkeneDonors.End.first?,
    LocalizedGenericMarkedRecalculation.readback_mirror,donor_hand _ _ physicalX,donor_hand _ _ physicalY]
  unfold expected
  cases permutationIsEven x <;> cases permutationIsEven y <;> cases a == start k 1 <;> cases k%2 == 1 <;> decide +kernel

end TetraStereo.Examples.CumuleneRingFamily

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.far_rank
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.public_bits
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.expected_iff_ring_wins
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.shared_expected_iff
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.shared_parity

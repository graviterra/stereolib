import TetraStereo.Examples.CumuleneRingDonorOrder
import TetraStereo.Examples.CumuleneRingArmOccurrences
import TetraStereo.Examples.CumuleneRingEndRank

/-! The public descriptor follows from a single mask-independent check at the
ring terminus. The check reads only constitutional and donor-occurrence data. -/
namespace TetraStereo.Examples.CumuleneRingFamily
open OneCenter Engine RawMolecule
open private start path run r from TetraStereo.Examples.CumuleneRingFamily
open private RawTrees.shared from TetraStereo.Examples.CumuleneRingRawTrees
open private RawTrees.core RawTrees.physicalOnce from TetraStereo.Examples.CumuleneRingAxis
open private RawTrees.donorNode from TetraStereo.Examples.CumuleneRingDonorTrees
open private near_exterior from TetraStereo.Examples.CumuleneRingEndRank
open private RingAlkeneAuxiliary.constitution? RingAlkeneAuxiliary.comparisonRoot? RingAlkeneAuxiliary.armWithDonors?
  RingAlkeneAuxiliary.tetraOrderIn? RingAlkeneAuxiliary.planWithCore? RingAlkeneAuxiliary.EndPlan.selection
  RingAlkeneAuxiliary.orderSides from TetraStereo.Engine.RingAlkeneAuxiliary
set_option autoImplicit false

private abbrev armData (k i : Nat) (root : CanonicalSourceTree) :=
  RingAlkeneAuxiliary.armWithDonors? (molecule k) (fun _ _ _ => some none) (start k i) root

/-- A check shared by all masks at a fixed order. It verifies the constitutional
tie and the corresponding singleton donor occurrences before core projection. -/
def ringArmAgreement? (k : Nat) : Option Unit := do
  let m := molecule k
  guard ((← RingAlkeneAuxiliary.constitution? m 0 (start k 0) (start k 1)) == .eq)
  let root ← RingAlkeneAuxiliary.comparisonRoot? m 0
  let (a,[(p,n)]) ← armData k 0 root | none
  let (b,[(q,v)]) ← armData k 1 root | none
  guard (a == b && p == q && n == RawTrees.donorNode k 0 && v == RawTrees.donorNode k 1)

private theorem agreement_inputs (k : Nat) (ok : ringArmAgreement? k = some ()) :
    RingAlkeneAuxiliary.constitution? (molecule k) 0 (start k 0) (start k 1) = some .eq ∧
    ∃ root layers addr, RingAlkeneAuxiliary.comparisonRoot? (molecule k) 0 = some root ∧
      armData k 0 root = some (layers,[(addr,RawTrees.donorNode k 0)]) ∧
      armData k 1 root = some (layers,[(addr,RawTrees.donorNode k 1)]) := by
  unfold ringArmAgreement? at ok
  obtain ⟨o,co,guarded⟩ := Option.bind_eq_some_iff.mp ok
  cases o
  case lt => contradiction
  case gt => contradiction
  change ((RingAlkeneAuxiliary.comparisonRoot? (molecule k) 0).bind _) = some () at guarded
  obtain ⟨root,hr,rest⟩ := Option.bind_eq_some_iff.mp guarded
  obtain ⟨⟨layers,ds⟩,hx,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i p n
  obtain ⟨⟨layers',ds'⟩,hy,eq⟩ := Option.bind_eq_some_iff.mp rest
  split at eq <;> try contradiction
  rename_i q v
  simp [guard] at eq
  aesop

/-- The source-tree position emitted for the sole donor on an unprojected arm. -/
def ringArmAddress? (k i : Nat) : Option (List Nat) := do
  let root ← RingAlkeneAuxiliary.comparisonRoot? (molecule k) 0
  let (_,[(addr,_)]) ← armData k i root | none
  return addr

/-- The only remaining checks before the public reader uses the shared
donor orders are the primary constitutional tie and equality of the two
ranked source addresses. Neither depends on the interior mask. -/
theorem ring_arm_agreement_iff (k : Nat) : ringArmAgreement? k = some () ↔
    RingAlkeneAuxiliary.constitution? (molecule k) 0 (start k 0) (start k 1) = some .eq ∧
      ringArmAddress? k 0 = ringArmAddress? k 1 := by
  obtain ⟨root,a,hr,ha⟩ := RawTrees.arm_profile k 0 (by decide)
  obtain ⟨r,b,hr',hb⟩ := RawTrees.arm_profile k 1 (by decide)
  rw [hr] at hr'
  obtain rfl := Option.some.inj hr'
  cases val : RingAlkeneAuxiliary.constitution? (molecule k) 0 (start k 0) (start k 1) with
  | none => simp [ringArmAgreement?,val]
  | some o =>
    cases o <;> simp [ringArmAgreement?,ringArmAddress?,armData,hr,ha,hb,val,guard]



theorem ring_end_parity_of_agreement (k : Nat) (ok : ringArmAgreement? k = some ())
    (s : RingCoreCopies.Edges) (sub : s.Sublist (interior k)) :
    ∃ x y, ringEnd? k s = some (start k 0,start k 1,.hands x y) ∧
      ((molecule k).writtenNeighbors (sharedDonor k)).Perm x ∧ ((molecule k).writtenNeighbors (sharedDonor k)).Perm y ∧
      permutationIsEven x = (s == interior k) ∧ permutationIsEven y = !(s == interior k) := by
  obtain ⟨tie,root,layers,addr,hr,hx,hy⟩ := agreement_inputs k ok
  obtain ⟨x,rx,px,ex⟩ := RawTrees.donor_sorter_parity k 0 s (by decide) sub
  obtain ⟨y,ry,py,ey⟩ := RawTrees.donor_sorter_parity k 1 s (by decide) sub
  simp only [hr,Option.bind_eq_bind,Option.bind_some] at rx ry
  refine ⟨x,y,?_,px,py,by simpa using ex,by simpa using ey⟩
  have depths : (RawTrees.donorNode k 0).depth = (RawTrees.donorNode k 1).depth := by
    simp [CanonicalBranchNode.depth,RawTrees.donorNode,path,run]
  unfold armData at hx hy
  change RingAlkeneAuxiliary.tetraOrderIn? _ (RingCoreCopies.project (RingCoreCopies.joins (axisBonds k))
    (RingCoreCopies.joins ((0,1)::s++[(k+1,k+2)])) root) _ = some x at rx
  change RingAlkeneAuxiliary.tetraOrderIn? _ (RingCoreCopies.project (RingCoreCopies.joins (axisBonds k))
    (RingCoreCopies.joins ((0,1)::s++[(k+1,k+2)])) root) _ = some y at ry
  simp only [List.cons_append] at rx ry
  have atoms : (RawTrees.donorNode k 0).atom = (RawTrees.donorNode k 1).atom := rfl
  simp [ringEnd?,RingAlkeneAuxiliary.planWithCore?,near_exterior,tie,RingAlkeneAuxiliary.orderSides,
    hr,hx,hy,atoms,depths,rx,ry,RingAlkeneAuxiliary.EndPlan.selection]

/-- One successful constitutional check certifies the public descriptor for
all subsets of this molecule's interior bonds, including the full set. -/
theorem public_of_arm_agreement (k : Nat) (ok : ringArmAgreement? k = some ())
    (s : RingCoreCopies.Edges) (sub : s.Sublist (interior k)) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) (geometry k (molecule k)) 0 (far k) s =
      some (expected k (s == interior k)) := by
  obtain ⟨x,y,read,px,py,ex,ey⟩ := ring_end_parity_of_agreement k ok s sub
  rw [shared_parity _ _ sub _ _ _ _ read px py,ex,ey]
  have diff : start k 0 ≠ start k 1 := by simp [start,r]
  have different : (start k 0 == start k 1) = false := beq_eq_false_iff_ne.mpr diff
  rw [different]
  cases s == interior k <;> rfl

end TetraStereo.Examples.CumuleneRingFamily

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.ring_end_parity_of_agreement
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.public_of_arm_agreement

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.ring_arm_agreement_iff

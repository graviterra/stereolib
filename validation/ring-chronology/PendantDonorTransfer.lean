import TetraStereo.Engine.RingFragmentTransfer
import TetraStereo.Engine.RingOccurrenceHandParity

/-! Can the two full outward constitutional keys at an alkene end determine
the ordered rays of a shared ring donor? These pairs test that implication
with both settings of the sole double-bond copy, holding each setting fixed. -/
namespace PendantDonorTransfer
open TetraStereo.OneCenter TetraStereo.Engine
open LocalizedGenericMarkedRecalculation (Geometry readback?)
open private relative_readback from TetraStereo.Engine.RingOccurrenceHandParity

inductive Fork | neutral | cation
  deriving DecidableEq, Repr

/-- The ring is 0–4–5–2–7–6–0. The shared donor 2 also bears H and the
tether 2–8–9–3. At the other alkene end, 1 bears H and X (methyl or F).
Writing X last preserves the identifiers of every hydrogen common to the pair. -/
private def skeleton (fork : Fork) (fluoro : Bool) : RawMolecule := Id.run do
  let c := AtomSpec.aliphatic .C
  let (atoms,extra) : List AtomSpec × List (Nat × Nat) := match fork with
    | .neutral => (List.replicate 16 c, [(3,14),(10,15)])
    | .cation => ((List.replicate 14 c).set 3 {c with charge := 1, explicitHydrogens? := some 0}, [])
  let edges := [(0,4),(4,5),(5,2),(0,6),(6,7),(7,2),(2,8),(8,9),(9,3),
    (3,10),(10,11),(3,12),(12,13)] ++ extra ++ [(1,atoms.length)]
  return {
    atoms := atoms ++ [if fluoro then .aliphatic .F else c]
    bonds := [⟨0,1,.double⟩] ++ edges.map fun (a,b) => ⟨a,b,.single⟩ }

def molecule (fork : Fork) (fluoro : Bool) := (skeleton fork fluoro).withExplicitHydrogens

def donorOrder (m : RawMolecule) (left suppress : Bool) := do
  let tree ← RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 0)
  let axis := [(0,1)]
  let view := RingCoreCopies.project (RingCoreCopies.joins axis)
    (RingCoreCopies.joins (if suppress then axis else [])) tree
  RingAlkeneAuxiliary.projectedDonorOrder? m 0 (if left then [4,5,2] else [6,7,2]) view

private def keys (m : RawMolecule) :=
  (RingEndocyclicClosure.armKey? m [0] 4, RingEndocyclicClosure.armKey? m [0] 6)

private def shares (m t : RawMolecule) (v : Nat) :=
  (RingFragmentTransfer.sharedArm? m t [] 0 v).isSome

private theorem sameArm {m t : RawMolecule} {v : Nat} (h : shares m t v = true) :
    RingEndocyclicClosure.armKey? m [0] v = RingEndocyclicClosure.armKey? t [0] v := by
  obtain ⟨k,_⟩ := Option.isSome_iff_exists.mp h
  exact k.property.1.trans k.property.2.symm

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem shared_keys (f : Fork) : keys (molecule f false) = keys (molecule f true) := by
  have cert : shares (molecule f false) (molecule f true) 4 = true ∧
      shares (molecule f false) (molecule f true) 6 = true := by cases f <;> decide +kernel
  exact Prod.ext (sameArm cert.1) (sameArm cert.2)

private def predicted (f : Fork) (fluoro left suppress : Bool) : List Nat :=
  let (incoming,outgoing_) := if left then (5,7) else (7,5)
  let h := if f == .neutral then 18 else 16
  let incomingFirst := match f with
    | .neutral => fluoro && !suppress
    | .cation => fluoro || !suppress
  if incomingFirst then [incoming,8,outgoing_,h] else [8,incoming,outgoing_,h]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
/-- All sixteen molecular reads, including the opposite copy policy on
each matched pair and the second occurrence of the very same donor. -/
theorem orders (f : Fork) (fluoro left suppress : Bool) :
    donorOrder (molecule f fluoro) left suppress = some (predicted f fluoro left suppress) := by
  cases f <;> cases fluoro <;> cases left <;> cases suppress <;> decide +kernel

private theorem admitted (f : Fork) (b : Bool) : (molecule f b).stereochemicalAdmissible? = true := by
  have raw : (skeleton f b).stereochemicalAdmissible? = true := by cases f <;> cases b <;> decide +kernel
  exact ((molecule f b).stereochemicalAdmissible?_eq_true_iff).mpr
    ((skeleton f b).withExplicitHydrogens_preserves_stereochemicalAdmissible
      ((skeleton f b).stereochemicalAdmissible?_eq_true_iff.mp raw))

/-- For each fixed policy and either occurrence, even both complete keys
together cannot determine the ordered donor rays on all admissible graphs. -/
theorem no_key_only_order (left suppress : Bool) :
    ¬ ∃ lookup : (Option RawMolecule.CanonicalBranchKey × Option RawMolecule.CanonicalBranchKey) →
      Option (List Nat), ∀ m : RawMolecule, m.stereochemicalAdmissible? = true →
      lookup (keys m) = donorOrder m left suppress := by
  rintro ⟨lookup,h⟩
  let f := if suppress then Fork.cation else Fork.neutral
  have collision : some (predicted f false left suppress) = some (predicted f true left suppress) := calc
    _ = donorOrder (molecule f false) left suppress := (orders f false left suppress).symm
    _ = lookup (keys (molecule f false)) := (h (molecule f false) (admitted f false)).symm
    _ = lookup (keys (molecule f true)) := congrArg lookup (shared_keys f)
    _ = donorOrder (molecule f true) left suppress := h (molecule f true) (admitted f true)
    _ = _ := orders f true left suppress
  have different : predicted f false left suppress ≠ predicted f true left suppress := by
    dsimp only [f]
    cases suppress <;> cases left <;> decide
  exact different (Option.some.inj collision)

/-- For every common coordinate assignment, the two donor readings are
opposite on the sensitive policy. Missing points and zero volumes propagate. -/
theorem hand_swap (f : Fork) (left : Bool) (g : Geometry) :
    let suppress := decide (f = .cation)
    (donorOrder (molecule f true) left suppress).bind (readback? g) =
      ((donorOrder (molecule f false) left suppress).bind (readback? g)).map RS.swap := by
  dsimp only
  simp only [orders]
  let a := predicted f false left (decide (f = .cation))
  let b := predicted f true left (decide (f = .cation))
  have perm : a.Perm b := by unfold a b; cases f <;> cases left <;> exact .swap _ _ _
  have four : a.length = 4 := by unfold a; cases f <;> cases left <;> rfl
  have distinct : a.Nodup := by unfold a; cases f <;> cases left <;> decide
  have odd : RawMolecule.permutationIsEven a ≠ RawMolecule.permutationIsEven b := by
    unfold a b
    cases f <;> cases left <;> decide
  simpa only [if_neg odd] using relative_readback g perm four distinct

end PendantDonorTransfer

assert_kernel_only PendantDonorTransfer.shared_keys
assert_kernel_only PendantDonorTransfer.orders
assert_kernel_only PendantDonorTransfer.no_key_only_order
assert_kernel_only PendantDonorTransfer.hand_swap

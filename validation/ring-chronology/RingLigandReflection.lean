import RingLigandExchange
import CyclicOximeCircuitReader

namespace RingLigandReflection
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingLigandExchange PartnerDonorBranches
open TetraStereo.UniversalProof.NativePhysicalChildTransport
open private atSite from PartnerDonorBranches
open private faceSkeleton? trace? from TetraStereo.Engine.RingMonoalkeneReport
open RingMonoalkeneReport.Exocyclic

def exchange : List (Nat × Nat) → (Nat ≃ Nat)
  | [] => Equiv.refl _
  | (a,b)::rest => (Equiv.swap a b).trans (exchange rest)

private def sites (pairs : List (Nat × Nat)) := pairs.flatMap fun p => [p.1,p.2]

private theorem unchanged {pairs : List (Nat × Nat)} {v} (outside : v ∉ sites pairs) :
    exchange pairs v = v := by
  induction pairs with
  | nil => rfl
  | cons pair ps ih =>
    obtain ⟨a,b⟩ := pair
    simp [sites] at outside
    exact (show exchange ps (Equiv.swap a b v) = v by
      rw [Equiv.swap_apply_of_ne_of_ne outside.1 outside.2.1]
      exact ih (by simpa [sites] using outside.2.2))

private def endpoints (m : RawMolecule) := m.bonds.flatMap fun e => [e.source,e.target]

private theorem noBonds {m : RawMolecule} {v} (outside : v ∉ endpoints m) : inventory m v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨b,hb,yes⟩ := List.mem_filterMap.mp hp
  have away : v ∉ [b.source,b.target] := fun h => outside (List.mem_flatMap.mpr ⟨b,hb,h⟩)
  simp at away
  simp [atSite,Ne.symm away.1,Ne.symm away.2] at yes

/-- The finite check sees every vertex where the exchange can act and
every bond endpoint. All omitted atom IDs are isolated fixed points. -/
def certify? (m : RawMolecule) (pairs : List (Nat × Nat)) : Option (PLift (Exchange m (exchange pairs))) := do
  let σ := exchange pairs
  let all := (sites pairs ++ endpoints m).dedup
  let ok := fun v => decide (m.atomAt? (σ v) = m.atomAt? v ∧
    ((inventory m v).map (mapCopy σ)).Perm (inventory m (σ v)))
  if pass : all.all ok then
    have verified (v : Nat) : m.atomAt? (σ v) = m.atomAt? v ∧
        ((inventory m v).map (mapCopy σ)).Perm (inventory m (σ v)) := by
      by_cases inside : v ∈ all
      · exact of_decide_eq_true (List.all_eq_true.mp pass v inside)
      · simp [all] at inside
        have fix := unchanged inside.1
        change σ v = v at fix
        simp [fix,noBonds inside.2]
    return ⟨⟨fun a => (verified a).1,fun a => (verified a).2⟩⟩
  else none

/-- Match the two H records on paired methylenes by their atom records,
including isotope, so local written H order has no chemical significance. -/
private def pairSite? (m : RawMolecule) (a b : Nat) : Option (List (Nat × Nat)) := do
  let hyd := fun v => (m.writtenNeighbors v).filter fun x => m.atomZAt x == 1
  let [h,j] := hyd a | none
  let [k,l] := hyd b | none
  let pair := fun x y => m.atomAt? x == m.atomAt? y
  if pair h k && pair j l then return [(a,b),(h,k),(j,l)]
  if pair h l && pair j k then return [(a,b),(h,l),(j,k)]
  none

def pairs? (m : RawMolecule) (i n : Nat) (f : RingFace) := do
  let (a,d) ← trace? m m.atomCount i f.nearA
  let (b,e) ← trace? m m.atomCount i f.nearB
  guard (d == f.center && e == f.center && a.length == b.length && ([i,n,d]++a++b).Nodup)
  let chunks ← (a.zip b).mapM (fun (x,y) => pairSite? m x y)
  return chunks.flatten

end RingLigandReflection
assert_kernel_only RingLigandReflection.certify?

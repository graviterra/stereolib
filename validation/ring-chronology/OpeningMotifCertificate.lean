import MethyleneOpening

namespace OpeningMotifCertificate
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule OpeningPriorityCertificate MethyleneOpening
open private isH fork3 fork2 methyl from MethyleneOpening
open private incidentAt? source forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary

private def endpoints (v : View) (k j : Nat) : List CanonicalSourceTree → Bool
  | [a,b,c,h] =>
    let tip := fun n t => (peel? v.mol n (forwardTree t)).map (nuclear v.mol 1)
    tip k a == some fork3 && tip k b == some fork2 && tip j c == some methyl &&
      isH v.mol (forwardTree h)
  | _ => false

/-- Discover the roles of all four physical rays by their unordered local
children and the two visible tip spheres. No sorted reference order is supplied. -/
def motif? (v : View) (k j : Nat) : Option (List Nat) := do
  guard (j ≤ k ∧ k+1 ≤ v.budget)
  let ss ← incidentAt? v.donor.history.reverse.tail none v.tree
  let ids := ss.map (fun s => (source s).atom)
  guard (ids.Nodup && ids.isPerm (v.mol.writtenNeighbors v.donor.atom))
  let chosen ← ss.permutations'.find? (endpoints v k j)
  return chosen.map (fun s => (source s).atom)

theorem sound {v : View} {k j : Nat} {ids} (yes : motif? v k j = some ids) : v.full? = some ids := by
  obtain ⟨_,bound,rest⟩ := Option.bind_eq_some_iff.mp yes
  have limits : j ≤ k ∧ k+1 ≤ v.budget := by
    by_contra bad
    simp only [guard,if_neg bad] at bound
    contradiction
  obtain ⟨ss,walk,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨row,found,answer⟩ := Option.bind_eq_some_iff.mp rest
  have perm := (List.mem_permutations'.mp (List.mem_of_find?_eq_some found)).symm
  have hit := List.find?_some found
  rcases row with _|⟨a,_|⟨b,_|⟨c,_|⟨h,_|⟨u,us⟩⟩⟩⟩⟩ <;> simp [endpoints] at hit
  rcases hit with ⟨⟨⟨⟨x,pa,ax⟩,⟨y,pb,by'⟩⟩,⟨z,pc,cz⟩⟩,hh⟩
  exact (direct_order limits.2 walk perm limits.1 pa pb pc ax by' cz hh).trans answer

end OpeningMotifCertificate
assert_kernel_only OpeningMotifCertificate.sound

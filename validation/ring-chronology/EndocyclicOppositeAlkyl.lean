import EndocyclicAlkylTree

/-! A real exterior alkyl child competes with three real carbons on
return to the opposite alkene carbon. The next addressed row decides. -/
namespace EndocyclicOppositeAlkyl
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open OpeningPriorityCertificate PartnerSortedContexts PartnerCorridorOrders
open EndocyclicAlkylBranch MethyleneOpening RingEndocyclicCoreCut
open private stack instTransCmpTableCompareTable from TetraStereo.Engine.RingRationalLigand
open private carbon from MethyleneOpening
open private observed from SaturatedCarbonProfiles
attribute [local instance] instTransCmpTableCompareTable

def returning (a : Fin 4) := stack 6 [shell a,carbon,carbon]
def competing (b c e : Fin 4) := stack 6 [shell b,shell c,shell e]
abbrev wins (a b c e : Fin 4) : Prop := max b (max c e) < a

private def witness (x y : Table) : ℚ :=
  if occurrences 6 x = occurrences 6 y then 1 else 6

/-- All possible child environments at the deciding horizon. A marker
count is required to transport the sign through arbitrarily many spacers. -/
private def signed (a b c e : Fin 4) : Prop :=
  let x := returning a
  let y := competing b c e
  x.take 2 = y.take 2 ∧ compareTable x y = (if wins a b c e then .gt else .lt) ∧
    occurrences (witness x y) x ≠ occurrences (witness x y) y

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem at_fork : ∀ a b c e : Fin 4, signed a b c e := by
  unfold signed
  decide +kernel

private theorem first {x y : Table} {a b c e} (hx : x.take 3 = returning a) (hy : y.take 3 = competing b c e) :
    let z := witness (returning a) (competing b c e)
    if wins a b c e then FirstGreater z 2 x y else FirstGreater z 2 y x := by
  obtain ⟨same,sign,count⟩ := at_fork a b c e
  have early : x.take 2 = y.take 2 := by
    rw [← hx,← hy] at same
    simpa only [List.take_take,show min 2 3 = 2 by decide] using same
  dsimp only
  split <;> rename_i h
  · refine ⟨early,?_,?_⟩
    · change compareTable (x.take 3) (y.take 3) = .gt
      rw [hx,hy,sign,if_pos h]
    · change occurrences _ (x.take 3) ≠ occurrences _ (y.take 3)
      rw [hx,hy]; exact count
  · refine ⟨early.symm,?_,?_⟩
    · change compareTable (y.take 3) (x.take 3) = .gt
      rw [hy,hx,Std.OrientedCmp.eq_swap (cmp := compareTable) (a := competing b c e),sign,if_neg h]; rfl
    · change occurrences _ (y.take 3) ≠ occurrences _ (x.take 3)
      rw [hy,hx]; exact Ne.symm count

/-- After k methylenes on either path, the ring wins exactly when the
one live child has more outward carbons than every opposing child.
Equality at the highest child degree is decided by the next child group.
Fuel d reads d+1 spheres, so the first strict comparison is sphere k+3. -/
theorem profile {x y : Table} {a b c e : Fin 4} (hx : x.take 3 = returning a)
    (hy : y.take 3 = competing b c e) (k d : Nat) :
    compareTable ((extend k x).take (d+1)) ((extend k y).take (d+1)) =
      if d < k+2 then .eq else if wins a b c e then .gt else .lt := by
  have f := first hx hy
  by_cases w : wins a b c e
  · rw [if_pos w] at f ⊢
    simpa only [Nat.add_comm 2 k] using observed (transfer f k) d
  · rw [if_neg w] at f ⊢
    rw [Std.OrientedCmp.eq_swap (cmp := compareTable) (a := (extend k x).take _),observed (transfer f k) d,Nat.add_comm 2 k]
    split <;> rfl

/-- Arbitrary deeper trees are permitted. On the actual occurrence trees
only the methylene walks and the three-row observations at their tips
are needed. -/
theorem measured {m : RawMolecule} {r p u v : Tree} {k a b c e}
    (ring : peel? m k r = some u) (pendant : peel? m k p = some v)
    (hr : nuclear m 2 u = returning a) (hp : nuclear m 2 v = competing b c e) (d : Nat) :
    compareTable (nuclear m d r) (nuclear m d p) =
      if d < k+2 then .eq else if wins a b c e then .gt else .lt := by
  have qr := (nuclear_prefix m (d := 2) (f := d+2) (by omega) u).trans hr
  have qp := (nuclear_prefix m (d := 2) (f := d+2) (by omega) v).trans hp
  rw [← nuclear_prefix m (d := d) (f := d+2+k) (by omega) r,
    ← nuclear_prefix m (d := d) (f := d+2+k) (by omega) p,peel_rows ring,peel_rows pendant]
  exact profile qr qp k d

open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private forward_children from PartnerNuclearLayers
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private child_tree from TetraStereo.Engine.RingInteriorCarbonRanks
open private stack_perm from PartnerCopyCorridor
open private leaf_rows from SaturatedRingRay
open private child child_seed expand from TetraStereo.Engine.RingEndocyclicCoreCut
open private deep_order from PartnerTetherForks
open private canonicalCopiesForBond flatMap_canonicalCopies_length_le incidentBondOrderSum_eq_sum
  eraseCanonicalParentCopy_length_lt_of_mem child_parent_copy_mem_rawCopies
  from TetraStereo.OneCenter.CIPAuthoritativeValenceBondingNumber

/-- At a real carbon of valence four, derive both terminal copies from
the written double bond and retain the actual unvisited exterior child.
The equation preserves its entire subtree at every depth. -/
theorem return_fork {m : RawMolecule} (ad : m.Admissible) {t : CanonicalSourceTree} {root side par gen}
    (built : RingCoreCopies.occurrenceTree? m gen (source t) = some t)
    (inc : source t ∈ m.canonicalChildren par) (live : (source t).provenance = .realAtom)
    (z : m.atomZAt (source t).atom = 6) (rootZ : m.atomZAt root = 6)
    (val : m.incidentBondOrderSum (source t).atom ≤ 4)
    (axis : m.bondOrder (source t).atom root = 2) (single : m.bondOrder (source t).atom side = 1)
    (nr : root ≠ (source t).atom) (pr : root ≠ (source t).parent) (seen : root ∈ (source t).history)
    (ns : side ≠ (source t).atom) (ps : side ≠ (source t).parent) (unseen : side ∉ (source t).history)
    (deep : 2 < (source t).history.length) :
    ∃ w ∈ children t, (source w).atom = side ∧ (source w).provenance = .realAtom ∧
      ∀ f, nuclear m (f+1) (forwardTree t) = stack 6 [nuclear m f (forwardTree w),carbon,carbon] := by
  let p := source t
  have head : p.history.head? = some p.atom := by rw [m.canonicalChildren_history _ _ inc]; rfl
  have size := (flatMap_canonicalCopies_length_le m p head ad.1 ad.2 m.bonds (fun _ h => h)).trans_eq
    (incidentBondOrderSum_eq_sum m p.atom).symm
  have less := eraseCanonicalParentCopy_length_lt_of_mem p.parent _ (child_parent_copy_mem_rawCopies ad.1 ad.2 inc)
  change (m.canonicalChildCopies p).length < _ at less
  have len := congrArg List.length (all_sources built)
  simp only [List.length_map] at len
  have w : (m.canonicalChildren p).length = (m.canonicalChildCopies p).length := by
    simp [canonicalChildren,CanonicalBranchNode.forcedLeaf,p,live]
  have bound : (children t).length ≤ 3 := by
    change (children t).length = (m.canonicalChildren p).length at len
    change m.incidentBondOrderSum p.atom ≤ 4 at val
    omega
  have pick {a i} (ne : a ≠ p.atom) (np : a ≠ p.parent) (positive : 0 < m.bondOrder p.atom a)
      (index : i < m.bondOrder p.atom a) : ∃ u ∈ children t, source u = child p (a,i) := by
    apply List.mem_map.mp
    rw [all_sources built,expand m p (by simp [p,CanonicalBranchNode.forcedLeaf,live])]
    exact List.mem_map_of_mem (child_seed m p a i ne np positive ((deep_order m p a deep).symm ▸ index))
  have axis' : m.bondOrder p.atom root = 2 := axis
  have single' : m.bondOrder p.atom side = 1 := single
  obtain ⟨x,xm,xc⟩ := pick (i := 0) nr pr (by rw [axis']; decide) (by rw [axis']; decide)
  obtain ⟨y,ym,yc⟩ := pick (i := 1) nr pr (by rw [axis']; decide) (by rw [axis']; decide)
  obtain ⟨u,um,uc⟩ := pick (i := 0) ns ps (by rw [single']; decide) (by rw [single']; decide)
  have xy : x ≠ y := by
    intro eq
    have bad := xc.symm.trans ((congrArg source eq).trans yc)
    simp [child,p,seen] at bad
  have ru : side ≠ root := fun eq => unseen (eq ▸ seen)
  have ua : (source u).atom = side := uc ▸ rfl
  have xa : (source x).atom = root := xc ▸ rfl
  have ya : (source y).atom = root := yc ▸ rfl
  have nd : [u,x,y].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
    exact ⟨⟨fun eq => ru (ua.symm.trans (eq ▸ xa)),fun eq => ru (ua.symm.trans (eq ▸ ya))⟩,xy,by simp⟩
  have contained : [u,x,y] ⊆ children t := by simpa using And.intro um (And.intro xm ym)
  obtain ⟨l,perm,sl⟩ := List.subperm_iff.mp (nd.subperm contained)
  have same := sl.eq_of_length_le (by have := perm.length_eq; change l.length ≤ 3; omega)
  have kids : (children t).Perm [u,x,y] := same ▸ perm.symm
  refine ⟨u,um,ua,by simp [uc,child,p,unseen],?_⟩
  intro f
  have terminal {n} (mem : n ∈ children t) (atom : (source n).atom = root) (dup : (source n).forcedLeaf = true) :
      nuclear m f (forwardTree n) = carbon := by
    obtain ⟨_,_,sub⟩ := child_tree built mem
    have nil := all_sources sub
    simp only [canonicalChildren,dup,ite_true] at nil
    exact leaf_rows (List.map_eq_nil_iff.mp nil) (atom ▸ rootZ) f
  have rx := terminal xm xa (by simp [xc,child,p,seen,CanonicalBranchNode.forcedLeaf])
  have ry := terminal ym ya (by simp [yc,child,p,CanonicalBranchNode.forcedLeaf])
  obtain ⟨n,cs⟩ := t
  change m.atomZAt n.atom = 6 at z
  simp only [forwardTree,forward_children,nuclear,z,List.map_map]
  exact (stack_perm (x := 6) (kids.map (fun j => nuclear m f (forwardTree j)))).trans
    (by simp only [List.map_cons,List.map_nil,rx,ry])

end EndocyclicOppositeAlkyl
assert_kernel_only EndocyclicOppositeAlkyl.measured
assert_kernel_only EndocyclicOppositeAlkyl.return_fork

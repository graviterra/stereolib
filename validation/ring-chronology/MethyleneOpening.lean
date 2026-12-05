import OpeningPriorityCertificate

/-! A methyl cap at any position on a third methylene arm. Two longer arms
lead to carbon forks of different heavy-atom coordination. -/
namespace MethyleneOpening
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand RingEndocyclicCoreCut
open OpeningPriorityCertificate PartnerCorridorOrders PartnerSortedContexts
open private stack from TetraStereo.Engine.RingRationalLigand
open private stack_perm from PartnerCopyCorridor
open private strict_take from TetraStereo.Engine.RingCoreDistance
open private ranked? from OpeningPriorityCertificate
open private incidentAt? source forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private before_H from PartnerFourRayOrder
open private recover_sort from TetraStereo.Examples.CumuleneRingDonorOrder
open private instTransCmpTableCompareTable from TetraStereo.Engine.RingRationalLigand
attribute [local instance] instTransCmpTableCompareTable

private def isH (m : RawMolecule) : Tree → Bool
  | .node a cs => m.atomZAt a == 1 && cs.isEmpty

private def spacer (m : RawMolecule) : List Tree → Bool
  | [_,h,j] => isH m h && isH m j
  | _ => false

/-- Inspect exactly one carbon, its two H leaves and its continuing direction.
The three children may be written in any order. -/
private def next? (m : RawMolecule) : Tree → Option Tree
  | .node a cs => do
    guard (m.atomZAt a == 6)
    let [x,_,_] ← cs.permutations'.find? (spacer m) | none
    return x

def peel? (m : RawMolecule) : Nat → Tree → Option Tree
  | 0,t => some t
  | k+1,t => (next? m t).bind (peel? m k)

private abbrev one : Table := [[([],1)]]
private abbrev carbon : Table := [[([],6)]]
private abbrev fork3 : Table := [[([],6)],[([0],6),([1],6),([2],6)]]
private abbrev fork2 : Table := [[([],6)],[([0],6),([1],6)]]
private abbrev methyl : Table := [[([],6)],[([0],1),([1],1),([2],1)]]

private theorem h_key {m : RawMolecule} {t : Tree} (h : isH m t = true) (f : Nat) :
    nuclear m f t = one := by
  obtain ⟨a,cs⟩ := t
  simp [isH] at h
  rcases h with ⟨z,rfl⟩
  cases f <;> simp only [nuclear,z,List.map_nil] <;> rfl

private theorem step {m t x} (found : next? m t = some x) (f : Nat) :
    nuclear m (f+1) t = extend 1 (nuclear m f x) := by
  obtain ⟨a,cs⟩ := t
  by_cases z : m.atomZAt a = 6
  · cases run : cs.permutations'.find? (spacer m) with
    | none => simp [next?,z,run] at found
    | some row =>
      have perm := List.mem_permutations'.mp (List.mem_of_find?_eq_some run)
      have test := List.find?_some run
      rcases row with _|⟨u,_|⟨h,_|⟨j,_|⟨v,vs⟩⟩⟩⟩ <;> simp [spacer] at test
      simp [next?,z,run] at found
      subst u
      rw [nuclear,z,stack_perm (perm.symm.map (nuclear m f))]
      simp only [List.map_cons,List.map_nil,h_key test.1,h_key test.2]
      rfl
  · simp [next?,z] at found

theorem peel_rows {m k t tip} (found : peel? m k t = some tip) (f : Nat) :
    nuclear m (f+k) t = extend k (nuclear m f tip) := by
  induction k generalizing t with
  | zero => cases found; rfl
  | succ k ih =>
    obtain ⟨x,h,rest⟩ := Option.bind_eq_some_iff.mp found
    rw [show f+(k+1) = (f+k)+1 by omega,step h,ih rest]
    rfl

private theorem extend_add (a b : Nat) (tail : Table) :
    extend (a+b) tail = extend a (extend b tail) := by
  induction a with
  | zero => simp [extend]
  | succ a ih => rw [Nat.succ_add,extend,ih]; rfl

private theorem extend_head {x : Table} (head : x.take 1 = carbon) (k : Nat) :
    (extend k x).take 1 = carbon := by cases k <;> first | exact head | rfl

private theorem shorter_head {x two : Table} (h : x.take 2 = two) :
    x.take 1 = two.take 1 := by
  simpa only [List.take_take, show min 1 2 = 1 by decide] using congrArg (List.take 1) h

private theorem forks {x y : Table} (a : x.take 2 = fork3) (b : y.take 2 = fork2) :
    FirstGreater 6 1 x y := by
  constructor
  · exact (shorter_head a).trans (shorter_head b).symm
  · rw [a,b]; decide
  · rw [a,b]; decide

private theorem beats_cap {y c : Table} (b : y.take 2 = fork2) (cap : c.take 2 = methyl) (g : Nat) :
    FirstGreater 6 1 (extend g y) c := by
  have root : y.take 1 = carbon := shorter_head b
  constructor
  · exact (extend_head root g).trans (shorter_head cap).symm
  · cases g with
    | zero => change compareTable (y.take 2) (c.take 2) = .gt; rw [b,cap]; decide
    | succ g =>
      change compareTable ((stack 6 [extend g y,one,one]).take (1+1)) _ = .gt
      rw [stack_take,cap]
      simp only [List.map_cons,List.map_nil,extend_head root]
      decide
  · cases g with
    | zero => change occurrences 6 (y.take 2) ≠ occurrences 6 (c.take 2); rw [b,cap]; decide
    | succ g =>
      change occurrences 6 ((stack 6 [extend g y,one,one]).take (1+1)) ≠ _
      rw [stack_take,cap]
      simp only [List.map_cons,List.map_nil,extend_head root]
      decide

/-- A and B each contain k spacers. Their two-sphere fork observations
are CCC and CC after a carbon head. The methyl cap can follow any j ≤ k
spacers on C. Through sphere k+2 the order is A > B > C > H; the first
two rays are indistinguishable through sphere k+1. -/
theorem ranked_corridors {m : RawMolecule} {a b c h x y z : Tree} {k j : Nat}
    (limit : j ≤ k) (pa : peel? m k a = some x) (pb : peel? m k b = some y)
    (pc : peel? m j c = some z) (ax : nuclear m 1 x = fork3)
    (by' : nuclear m 1 y = fork2) (cz : nuclear m 1 z = methyl) (hh : isH m h = true) :
    let key := nuclear m (k+1)
    compareTable (key a) (key b) = .gt ∧ compareTable (key b) (key c) = .gt ∧
    compareTable (key c) (key h) = .gt ∧ (key a).take (k+1) = (key b).take (k+1) := by
  dsimp only
  let g := k-j
  let u := nuclear m (1+g) z
  have uc : u.take 2 = methyl := (nuclear_prefix m (d := 1) (f := 1+g) (by omega) z).trans cz
  have ak : nuclear m (k+1) a = extend k fork3 := by simpa only [Nat.add_comm 1 k,ax] using peel_rows pa 1
  have bk : nuclear m (k+1) b = extend k fork2 := by simpa only [Nat.add_comm 1 k,by'] using peel_rows pb 1
  have ck : nuclear m (k+1) c = extend j u := by
    rw [show k+1 = (1+g)+j by dsimp [g]; omega,peel_rows pc]
  have ab := PartnerCorridorOrders.transfer (forks (x := fork3) (y := fork2) rfl rfl) k
  have bc := (PartnerCorridorOrders.transfer (beats_cap (y := fork2) rfl uc g) j).full
  have orderB : compareTable (extend k fork2) (extend j u) = .gt := by
    rwa [show k = j+g by dsimp [g]; omega,extend_add]
  have ch : (extend j u).take 1 = carbon := extend_head (shorter_head uc) j
  rw [ak,bk,ck,h_key hh]
  exact ⟨ab.full,orderB,before_H _ ch,by simpa [Nat.add_comm] using ab.earlier⟩

/-- This unordered structural witness suffices for the actual compiler read
on an arbitrary molecule. No complete branch table or donor rank is an input. -/
theorem direct_order {v : View} {ss : List CanonicalSourceTree} {a b c h : CanonicalSourceTree}
    {x y z : Tree} {k j : Nat} (fuel : k+1 ≤ v.budget)
    (inventory : incidentAt? v.donor.history.reverse.tail none v.tree = some ss)
    (four : ss.Perm [a,b,c,h]) (limit : j ≤ k)
    (pa : peel? v.mol k (forwardTree a) = some x) (pb : peel? v.mol k (forwardTree b) = some y)
    (pc : peel? v.mol j (forwardTree c) = some z) (ax : nuclear v.mol 1 x = fork3)
    (by' : nuclear v.mol 1 y = fork2) (cz : nuclear v.mol 1 z = methyl)
    (hh : isH v.mol (forwardTree h) = true) :
    v.full? = some ([a,b,c,h].map fun s => (source s).atom) := by
  let key := fun t => nuclear v.mol (k+1) (forwardTree t)
  obtain ⟨ab,bc,ch,_⟩ := ranked_corridors limit pa pb pc ax by' cz hh
  change compareTable (key a) (key b) = .gt at ab
  change compareTable (key b) (key c) = .gt at bc
  change compareTable (key c) (key h) = .gt at ch
  have ac := Std.TransCmp.gt_trans ab bc
  have bh := Std.TransCmp.gt_trans bc ch
  have ah := Std.TransCmp.gt_trans ac ch
  have ord : [a,b,c,h].Pairwise (fun x y => compareTable (key x) (key y) = .gt) := by
    simp [List.pairwise_cons,ab,ac,ah,bc,bh,ch]
  have sorted := recover_sort (fun x y => compareTable (key x) (key y) != Ordering.lt) _ _ four (ord.imp (by
    intro x y gt
    have rev := Std.OrientedCmp.eq_swap (cmp := compareTable) (a := key y) (b := key x)
    simp [rev,gt]))
  apply v.sound (h := k+2)
  simp only [View.atDepth?,inventory,Option.bind_some,bind,Nat.min_eq_left fuel,ranked?]
  dsimp only [key] at sorted ab bc ch
  simp [sorted,ab,bc,ch]

end MethyleneOpening
assert_kernel_only MethyleneOpening.peel_rows
assert_kernel_only MethyleneOpening.ranked_corridors
assert_kernel_only MethyleneOpening.direct_order

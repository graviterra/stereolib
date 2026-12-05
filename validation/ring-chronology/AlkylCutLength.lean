import ExpandedMethylene

/-! Two ordinary saturated alkyl rays in the addressed Rule 1a reader.
The terminal methyl has three hydrogen leaves, in any order. -/
namespace AlkylCutLength
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingEndocyclicCoreCut RingRationalLigand
open OpeningPriorityCertificate MethyleneOpening PartnerCorridorOrders PartnerSortedContexts
open private isH h_key one carbon methyl extend_add extend_head from MethyleneOpening
open private strict_take from TetraStereo.Engine.RingCoreDistance
open private stack from TetraStereo.Engine.RingRationalLigand
open private stack_perm from PartnerCopyCorridor
open private instTransCmpTableCompareTable from TetraStereo.Engine.RingRationalLigand
attribute [local instance] instTransCmpTableCompareTable

/-- k counts methylenes preceding the methyl tip. The ray contains k+1 carbons. -/
def Alkyl (m : RawMolecule) (k : Nat) (t : Tree) : Prop :=
  ∃ a cs h i j, peel? m k t = some (.node a cs) ∧ m.atomZAt a = 6 ∧ cs.Perm [h,i,j] ∧
    isH m h = true ∧ isH m i = true ∧ isH m j = true

private def full (k : Nat) := extend k methyl

private theorem high {m k t} (shape : Alkyl m k t) (d : Nat) (enough : k+1 ≤ d) :
    nuclear m d t = full k := by
  obtain ⟨a,cs,h,i,j,walk,z,perm,hh,hi,hj⟩ := shape
  let q := d-(k+1)
  have tip : nuclear m (q+1) (.node a cs) = methyl := by
    rw [nuclear,z,stack_perm (perm.map (nuclear m q))]
    simp only [List.map_cons,List.map_nil,h_key hh,h_key hi,h_key hj]
    rfl
  rw [show d = (q+1)+k by dsimp [q]; omega,peel_rows walk,tip]
  rfl

/-- Every finite observation is exactly a prefix of the complete chain
profile, including the terminal hydrogens at the last observable sphere. -/
theorem rows {m k t} (shape : Alkyl m k t) (d : Nat) :
    nuclear m d t = (full k).take (d+1) := by
  let b := max d (k+1)
  have see := nuclear_prefix m (Nat.le_max_left d (k+1)) t
  exact see.symm.trans (congrArg (List.take (d+1)) (high shape b (Nat.le_max_right ..)))

private theorem farther (a b : Nat) (h : b < a) : FirstGreater 6 (b+1) (full a) (full b) := by
  let gap := a-(b+1)
  have head : methyl.take 1 = carbon := rfl
  have diff : FirstGreater 6 1 (extend (gap+1) methyl) methyl := by
    constructor
    · rfl
    · change compareTable ((stack 6 [extend gap methyl,one,one]).take (1+1)) _ = .gt
      rw [stack_take]
      simp only [List.map_cons,List.map_nil,extend_head head]
      decide
    · change occurrences 6 ((stack 6 [extend gap methyl,one,one]).take (1+1)) ≠ _
      rw [stack_take]
      simp only [List.map_cons,List.map_nil,extend_head head]
      decide
  have eq : a = b+(gap+1) := by dsimp [gap]; omega
  simpa only [full,eq,extend_add b (gap+1),Nat.add_comm 1 b] using transfer diff b

private theorem prefix_order {x y : Table} {k d} (first : FirstGreater 6 k x y) :
    compareTable (x.take d) (y.take d) = if d ≤ k then .eq else .gt := by
  split
  next le =>
    have same := congrArg (List.take d) first.earlier
    simp only [List.take_take,Nat.min_eq_left le] at same
    rw [same]
    exact Std.ReflCmp.compare_self
  next gt =>
    have le : k+1 ≤ d := by omega
    have sign : compareTable ((x.take d).take (k+1)) ((y.take d).take (k+1)) = .gt := by
      simpa only [List.take_take,Nat.min_eq_left le] using first.ordered
    exact (strict_take _ (k+1) (x.take d) (y.take d) (by
      rw [show ((x.take d).take _).compareLex _ ((y.take d).take _) = .gt from sign]; decide)).trans sign

/-- Complete three-way decision, at every horizon and for arbitrary
recognized rays, even when they were materialized on different molecules.
Fuel d observes d+1 spheres. -/
theorem compare_lengths {m₁ m₂ k l t u} (a : Alkyl m₁ k t) (b : Alkyl m₂ l u) (d : Nat) :
    compareTable (nuclear m₁ d t) (nuclear m₂ d u) =
      if d ≤ min k l then .eq else compare k l := by
  rw [rows a,rows b]
  rcases lt_trichotomy k l with less|rfl|more
  · rw [Nat.min_eq_left less.le,show compare k l = .lt from compare_lt_iff_lt.mpr less]
    have rev := prefix_order (d := d+1) (farther l k less)
    rw [Std.OrientedCmp.eq_swap (cmp := compareTable) (a := (full k).take (d+1)) (b := (full l).take (d+1)),rev]
    split <;> split <;> first | rfl | omega
  · simp [show compareTable ((full k).take (d+1)) ((full k).take (d+1)) = .eq from Std.ReflCmp.compare_self]
  · rw [Nat.min_eq_right more.le,show compare k l = .gt from compare_gt_iff_gt.mpr more,prefix_order (farther k l more)]
    split <;> split <;> first | rfl | omega

end AlkylCutLength
assert_kernel_only AlkylCutLength.rows
assert_kernel_only AlkylCutLength.compare_lengths

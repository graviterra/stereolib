import SaturatedRingRay

/-! Compare saturated carbon-arm profiles with zero-valued phantom
atoms explicitly attached to each terminal ring duplicate. -/
namespace SaturatedCarbonProfiles
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open PartnerCorridorOrders PartnerSortedContexts OpeningPriorityCertificate
open private strict_take from TetraStereo.Engine.RingCoreDistance
open private carbon methyl one extend_head extend_add from MethyleneOpening
open private stack instTransCmpTableCompareTable from TetraStereo.Engine.RingRationalLigand
attribute [local instance] instTransCmpTableCompareTable

private theorem observed {z k} {a b : Table} (h : FirstGreater z k a b) (d : Nat) :
    compareTable (a.take (d+1)) (b.take (d+1)) = if d < k then .eq else .gt := by
  split
  next lt =>
    have equal := congrArg (List.take (d+1)) h.earlier
    simp only [List.take_take,Nat.min_eq_left (show d+1 ≤ k by omega)] at equal
    rw [equal]
    exact Std.ReflCmp.compare_self
  next ge =>
    have sub : k+1 ≤ d+1 := by omega
    have stable := strict_take (compareSparseCanonicalLayer compareRule1aValue) (k+1) (a.take (d+1)) (b.take (d+1))
    have gt : compareTable ((a.take (d+1)).take (k+1)) ((b.take (d+1)).take (k+1)) = .gt := by
      simpa only [List.take_take,Nat.min_eq_left sub] using h.ordered
    exact (stable (by rw [show ((a.take (d+1)).take _).compareLex _ ((b.take (d+1)).take _) = .gt from gt]; decide)).trans gt

inductive Tip where | ringCopy | realMethyl deriving DecidableEq

/-- A duplicated carbon has three zero-valued phantom children in the
padded representation. A real methyl has three hydrogen children. -/
def tipTable (padded : Bool) : Tip → Table
  | .ringCopy => if padded then stack 6 [[[([],0)]],[[([],0)]],[[([],0)]]] else carbon
  | .realMethyl => methyl

def profile (padded : Bool) (tip : Tip) (spacers : Nat) := extend spacers (tipTable padded tip)

private theorem head (p : Bool) (t : Tip) : (tipTable p t).take 1 = carbon := by
  cases t <;> cases p <;> rfl

private theorem continues (p : Bool) (a b : Tip) (gap : Nat) :
    FirstGreater 6 1 (extend (gap+1) (tipTable p a)) (tipTable p b) := by
  constructor
  · exact (head p b).symm
  · change compareTable ((stack 6 [extend gap (tipTable p a),one,one]).take (1+1)) _ = .gt
    rw [stack_take]
    simp only [List.map_cons,List.map_nil,extend_head (head p a)]
    cases b <;> cases p <;> decide
  · change occurrences 6 ((stack 6 [extend gap (tipTable p a),one,one]).take (1+1)) ≠ _
    rw [stack_take]
    simp only [List.map_cons,List.map_nil,extend_head (head p a)]
    cases b <;> cases p <;> decide

private theorem longer (p : Bool) (a b : Tip) {k l : Nat} (more : l < k) (d : Nat) :
    compareTable ((profile p a k).take (d+1)) ((profile p b l).take (d+1)) =
      if d ≤ l then .eq else .gt := by
  let gap := k-(l+1)
  have sum : k = l+(gap+1) := by dsimp [gap]; omega
  simpa only [profile,sum,extend_add l (gap+1),show d < 1+l ↔ d ≤ l by omega]
    using observed (transfer (continues p a b gap) l) d

private theorem methyl_wins (p : Bool) (k d : Nat) :
    compareTable ((profile p .realMethyl k).take (d+1)) ((profile p .ringCopy k).take (d+1)) =
      if d ≤ k then .eq else .gt := by
  have first : FirstGreater 1 1 (tipTable p .realMethyl) (tipTable p .ringCopy) := by
    cases p <;> constructor <;> decide
  simpa only [profile,show d < 1+k ↔ d ≤ k by omega] using observed (transfer first k) d

def tipOrder : Tip → Tip → Ordering
  | .realMethyl,.ringCopy => .gt
  | .ringCopy,.realMethyl => .lt
  | _,_ => .eq

/-- The complete three-way rule, at every sphere for any pair of these
profiles. At equal carbon count only the terminal kinds can decide. -/
theorem order (p : Bool) (a b : Tip) (k l d : Nat) :
    compareTable ((profile p a k).take (d+1)) ((profile p b l).take (d+1)) =
      if d ≤ min k l then .eq else if k = l then tipOrder a b else compare k l := by
  rcases lt_trichotomy k l with lt|rfl|gt
  · rw [Nat.min_eq_left lt.le,if_neg lt.ne,compare_lt_iff_lt.mpr lt,Std.OrientedCmp.eq_swap (cmp := compareTable),
      longer p b a lt d]
    split <;> rfl
  · simp only [Nat.min_self]
    cases a <;> cases b
    · simp [tipOrder,Std.ReflCmp.compare_self]
    · rw [Std.OrientedCmp.eq_swap (cmp := compareTable),methyl_wins]
      split <;> rfl
    · exact methyl_wins p k d
    · simp [tipOrder,Std.ReflCmp.compare_self]
  · rw [Nat.min_eq_right gt.le,if_neg gt.ne',compare_gt_iff_gt.mpr gt,longer p a b gt d]

theorem phantom_invariance (a b : Tip) (k l d : Nat) :
    compareTable ((profile true a k).take (d+1)) ((profile true b l).take (d+1)) =
      compareTable ((profile false a k).take (d+1)) ((profile false b l).take (d+1)) := by
  rw [order,order]

/-- A raw path presented to the unified comparison. -/
inductive Branch (m : RawMolecule) (root : Nat) where
  | chain (arm : AlkylGraphPath.Arm m root)
  | ring (cycle : SaturatedRingRay.Cycle m root)

def Branch.tip {m root} : Branch m root → Tip
  | .chain _ => .realMethyl
  | .ring _ => .ringCopy

def Branch.spacers {m root} : Branch m root → Nat
  | .chain a => a.spacers.length
  | .ring c => c.size-1

def Branch.neighbor {m root} : Branch m root → Nat
  | .chain a => a.spacers.headD a.tip
  | .ring c => c.middle.headD c.penultimate

open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem realized {m : RawMolecule} {root} (ad : m.Admissible) (rootIn : root < m.atomCount)
    (b : Branch m root) :
    ∃ t u, RingCoreCopies.occurrenceTree? m.withExplicitHydrogens (m.withExplicitHydrogens.atomCount+2)
      (canonicalCenterRoot root) = some t ∧ u ∈ children t ∧ (source u).atom = b.neighbor ∧
      ∀ d, nuclear m.withExplicitHydrogens d (forwardTree u) = (profile false b.tip b.spacers).take (d+1) := by
  cases b with
  | ring c => exact SaturatedRingRay.rows ad c
  | chain a =>
    obtain ⟨t,u,built,mem,atom,shape⟩ := AlkylGraphPath.realized ad rootIn a
    exact ⟨t,u,built,mem,atom,AlkylCutLength.rows shape⟩

/-- On the actual root tree, either representation of ring duplicates
gives the physical pair comparison at every depth. -/
theorem physical {m : RawMolecule} {root} (ad : m.Admissible) (rootIn : root < m.atomCount)
    (a b : Branch m root) :
    ∃ t u v, RingCoreCopies.occurrenceTree? m.withExplicitHydrogens (m.withExplicitHydrogens.atomCount+2)
      (canonicalCenterRoot root) = some t ∧ u ∈ children t ∧ v ∈ children t ∧
      (source u).atom = a.neighbor ∧ (source v).atom = b.neighbor ∧
      ∀ d padded, compareTable (nuclear m.withExplicitHydrogens d (forwardTree u))
        (nuclear m.withExplicitHydrogens d (forwardTree v)) =
        compareTable ((profile padded a.tip a.spacers).take (d+1)) ((profile padded b.tip b.spacers).take (d+1)) := by
  obtain ⟨t,u,built,um,ua,hu⟩ := realized ad rootIn a
  obtain ⟨t',v,built',vm,va,hv⟩ := realized ad rootIn b
  have eq := Option.some.inj (built.symm.trans built')
  subst t'
  refine ⟨t,u,v,built,um,vm,ua,va,?_⟩
  intro d padded
  rw [hu,hv,order,order]

end SaturatedCarbonProfiles
assert_kernel_only SaturatedCarbonProfiles.order
assert_kernel_only SaturatedCarbonProfiles.phantom_invariance
assert_kernel_only SaturatedCarbonProfiles.physical

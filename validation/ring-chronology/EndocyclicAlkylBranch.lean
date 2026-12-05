import EndocyclicFreshFace

/-! How the first carbon fork in a saturated pendant changes the fresh
endocyclic Rule 1a comparison. Deep structure past the fork is arbitrary. -/
namespace EndocyclicAlkylBranch
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open EndocyclicDoubleReturn PartnerCorridorOrders PartnerSortedContexts MethyleneOpening
open OpeningPriorityCertificate
open private stack instTransCmpTableCompareTable from TetraStereo.Engine.RingRationalLigand
open private carbon one extend_add extend_head shorter_head from MethyleneOpening
open private observed from SaturatedCarbonProfiles
attribute [local instance] instTransCmpTableCompareTable

/-- One intact saturated carbon reached by a single bond. The index counts
its forward carbon neighbours. The remaining valences carry hydrogen. -/
def shell (i : Fin 4) : Table :=
  stack 6 (List.replicate i.val carbon ++ List.replicate (3-i.val) one)

/-- Only the first two rows of a quaternary carbon, or three rows of
a methine with two ordinary saturated carbon children, are inspected. -/
inductive Fork (tail : Table) : Bool → Prop
  | methine (i j : Fin 4) (rows : tail.take 3 = stack 6 [shell i,shell j,one]) : Fork tail false
  | quaternary (rows : tail.take 2 = shell 3) : Fork tail true

private theorem two {x q} (f : Fork x q) : x.take 2 = if q then shell 3 else returnTable := by
  cases f with
  | quaternary rows => exact rows
  | methine i j rows =>
    have h := congrArg (List.take 2) rows
    simp only [List.take_take,show min 2 3 = 2 by decide] at h
    rw [h]
    fin_cases i <;> fin_cases j <;> rfl

private theorem head {x q} (f : Fork x q) : x.take 1 = carbon := by
  have h := shorter_head (two f)
  cases q <;> exact h

private theorem spacer_two {x} (h : x.take 1 = carbon) (g : Nat) :
    (extend (g+1) x).take 2 = shell 1 := by
  change (stack 6 [extend g x,one,one]).take (1+1) = _
  rw [stack_take]
  simp only [List.map_cons,List.map_nil,extend_head h]
  rfl

private theorem fork_over_spacer {x q} (f : Fork x q) {y} (h : y.take 1 = carbon) (g : Nat) :
    FirstGreater 6 1 x (extend (g+1) y) := by
  constructor
  · exact (head f).trans (extend_head h _).symm
  · change compareTable (x.take 2) ((extend (g+1) y).take 2) = .gt
    rw [two f,spacer_two h]
    cases q <;> decide
  · change occurrences 6 (x.take 2) ≠ occurrences 6 ((extend (g+1) y).take 2)
    rw [two f,spacer_two h]
    cases q <;> decide

private theorem return_over_spacer {y} (h : y.take 1 = carbon) (g : Nat) :
    FirstGreater 6 1 returnTable (extend (g+1) y) := by
  constructor
  · exact (extend_head h _).symm
  · change compareTable _ ((extend (g+1) y).take 2) = .gt
    rw [spacer_two h]; decide
  · change occurrences 6 _ ≠ occurrences 6 ((extend (g+1) y).take 2)
    rw [spacer_two h]; decide

private theorem extra (i j : Fin 4) : ∃ z, FirstGreater z 2 (stack 6 [shell i,shell j,one]) returnTable := by
  refine ⟨if i.val = 3 ∧ j.val = 3 then 6 else 1,?_⟩
  fin_cases i <;> fin_cases j <;> constructor <;> decide

private theorem aligned {x q} (f : Fork x q) : ∃ z, FirstGreater z (if q then 1 else 2) x returnTable := by
  have twoRows := two f
  cases f with
  | quaternary rows =>
    refine ⟨6,?_⟩
    constructor
    · exact (shorter_head rows).trans (by rfl)
    · change compareTable (x.take 2) _ = .gt
      rw [rows]; decide
    · change occurrences 6 (x.take 2) ≠ _
      rw [rows]; decide
  | methine i j rows =>
    obtain ⟨z,h⟩ := extra i j
    have size : (stack 6 [shell i,shell j,one]).take 3 = stack 6 [shell i,shell j,one] := by
      fin_cases i <;> fin_cases j <;> rfl
    refine ⟨z,twoRows,?_,?_⟩
    · change compareTable (x.take 3) (returnTable.take 3) = .gt
      rw [rows,← size]
      exact h.ordered
    · change occurrences z (x.take 3) ≠ occurrences z (returnTable.take 3)
      rw [rows,← size]
      exact h.counted

/-- k ring methylenes and b pendant methylenes precede the return and
the first fork. Sphere I contains the first atom of each ligand. -/
def firstSphere (k b : Nat) (quaternary : Bool) :=
  min k b + (if k = b ∧ quaternary = false then 3 else 2)

/-- Ring versus pendant at every horizon, including long enough to
observe arbitrary additional branching in the rest of the pendant. -/
theorem profile {x q} (f : Fork x q) (k b d : Nat) :
    compareTable ((extend k returnTable).take (d+1)) ((extend b x).take (d+1)) =
      if d+1 < firstSphere k b q then .eq else if k < b then .gt else .lt := by
  rcases lt_trichotomy k b with early|rfl|late
  · let g := b-(k+1)
    have e : b = k+(g+1) := by dsimp [g]; omega
    have h := observed (transfer (return_over_spacer (head f) g) k) d
    rw [firstSphere,Nat.min_eq_left early.le,if_neg (by omega : ¬(k = b ∧ q = false)),if_pos early]
    simpa only [e,extend_add k (g+1),show d+1 < k+2 ↔ d < 1+k by omega] using h
  · obtain ⟨z,h⟩ := aligned f
    rw [Std.OrientedCmp.eq_swap (cmp := compareTable) (a := (extend k returnTable).take (d+1)),
      observed (transfer h k) d]
    cases q <;> simp only [firstSphere,min_self,if_true,if_false,and_self,reduceCtorEq, and_false,Nat.lt_irrefl]
      <;> split <;> split <;> first | rfl | omega
  · let g := k-(b+1)
    have e : k = b+(g+1) := by dsimp [g]; omega
    have h := observed (transfer (fork_over_spacer f (y := returnTable) rfl g) b) d
    rw [firstSphere,Nat.min_eq_right late.le,if_neg (by omega : ¬(k = b ∧ q = false)),if_neg (by omega : ¬ k < b)]
    rw [e,extend_add b (g+1),Std.OrientedCmp.eq_swap (cmp := compareTable)
      (a := (extend b (extend (g+1) returnTable)).take (d+1)),h]
    split <;> split <;> first | rfl | omega

/-- The pendant is recognized on an actual occurrence tree by walking
through CH₂ groups and looking at no more than three rows at its fork. -/
theorem measured {m b t tip q} (walk : peel? m b t = some tip)
    (fork : Fork (nuclear m 2 tip) q) (k d : Nat) :
    compareTable ((extend k returnTable).take (d+1)) (nuclear m d t) =
      if d+1 < firstSphere k b q then .eq else if k < b then .gt else .lt := by
  have atTwo := nuclear_prefix m (d := 2) (f := d+2) (by omega) tip
  have enough : Fork (nuclear m (d+2) tip) q := by
    cases fork with
    | methine i j rows =>
      apply Fork.methine i j
      simpa only [← atTwo,List.take_take,min_self] using rows
    | quaternary rows =>
      apply Fork.quaternary
      simpa only [← atTwo,List.take_take,show min 2 3 = 2 by decide] using rows
  have seen := nuclear_prefix m (d := d) (f := (d+2)+b) (by omega) t
  rw [← seen,peel_rows walk]
  exact profile enough k b d

open OccurrenceNuclearKey
open AuthoritativeCIPMoleculeCursorRanking
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private root_arm next_row from EndocyclicFreshKeys
open private project from TetraStereo.Engine.RingRationalLigand

/-- Recover the public keys for both arms and their actual full Rule 1a
order. Inputs specify a ring in the written graph and a local fork witness
on a live child in its hydrogen-expanded occurrence tree. -/
theorem keys {m : RawMolecule} {root t u tip b q} (ad : m.Admissible) (r : Ring m root)
    (dom : Ordinary m.withExplicitHydrogens)
    (built : RingCoreCopies.occurrenceTree? m.withExplicitHydrogens
      (m.withExplicitHydrogens.atomCount+2) (canonicalCenterRoot root) = some t)
    (child : u ∈ children t) (live : (source u).forcedLeaf = false)
    (walk : peel? m.withExplicitHydrogens b (forwardTree u) = some tip)
    (fork : Fork (nuclear m.withExplicitHydrogens 2 tip) q)
    (budget : b+1 ≤ m.withExplicitHydrogens.atomCount) :
    ∃ x y, RingEndocyclicClosure.armKey? m.withExplicitHydrogens [root] r.first = some x ∧
      RingEndocyclicClosure.armKey? m.withExplicitHydrogens [root] (source u).atom = some y ∧
      RingEndocyclicClosure.rule1a x y = (if r.spacers < b then .gt else .lt) := by
  let out := m.withExplicitHydrogens
  have old : root < m.atomCount := listGet?_eq_some_implies_lt _ _ _ r.rootCarbon
  have inside : root < out.atomCount := by dsimp [out]; rw [RawExpandedIntakeConstruction.withExplicitHydrogens_atomCount_eq_sum]; omega
  obtain ⟨tree,v,rt,mem,name,ringRows⟩ := EndocyclicDoubleReturn.rows ad r
  have eq := Option.some.inj (built.symm.trans rt)
  subst tree
  obtain ⟨x,hx,px⟩ := root_arm dom inside built mem (by rw [ringRows]; exact next_row (tail := returnTable) rfl r.rest.length)
  obtain ⟨y,hy,py⟩ := EndocyclicFreshKeys.real_arm dom inside built child live
  refine ⟨x,y,name ▸ hx,hy,?_⟩
  change compareSparseCanonicalLayers compareCIPAtomicLabel x.rule1a y.rule1a = _
  rw [← compare_projection]
  change compareTable (project x) (project y) = _
  rw [px,py,ringRows,measured walk fork]
  have high : firstSphere r.spacers b q ≤ out.atomCount+1+1 := by
    unfold firstSphere
    have h := Nat.min_le_right r.spacers b
    change b+1 ≤ out.atomCount at budget
    split <;> omega
  exact if_neg (Nat.not_lt_of_le high)

end EndocyclicAlkylBranch
assert_kernel_only EndocyclicAlkylBranch.profile
assert_kernel_only EndocyclicAlkylBranch.keys

import EndocyclicDoubleReturn

/-! Exact first sphere for an H-bearing endocyclic alkene returning to
the substituted end under the fresh endpoint construction. -/
namespace EndocyclicFreshOrder
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open PartnerCorridorOrders PartnerSortedContexts OpeningPriorityCertificate EndocyclicDoubleReturn
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private observed from SaturatedCarbonProfiles
open private methyl carbon one extend_head extend_add from MethyleneOpening
open private stack from TetraStereo.Engine.RingRationalLigand

private theorem fork_beats_chain (gap : Nat) :
    FirstGreater 6 1 returnTable (extend gap methyl) := by
  cases gap with
  | zero => constructor <;> decide
  | succ g =>
    have head : methyl.take 1 = carbon := rfl
    constructor
    · rfl
    · change compareTable _ ((stack 6 [extend g methyl,one,one]).take (1+1)) = .gt
      rw [stack_take]
      simp only [List.map_cons,List.map_nil,extend_head head]
      decide
    · change occurrences 6 _ ≠ occurrences 6 ((stack 6 [extend g methyl,one,one]).take (1+1))
      rw [stack_take]
      simp only [List.map_cons,List.map_nil,extend_head head]
      decide

private theorem continues (g : Nat) : FirstGreater 6 1 (extend (g+1) returnTable) methyl := by
  have head : returnTable.take 1 = carbon := rfl
  constructor
  · rfl
  · change compareTable ((stack 6 [extend g returnTable,one,one]).take (1+1)) _ = .gt
    rw [stack_take]
    simp only [List.map_cons,List.map_nil,extend_head head]
    decide
  · change occurrences 6 ((stack 6 [extend g returnTable,one,one]).take (1+1)) ≠ _
    rw [stack_take]
    simp only [List.map_cons,List.map_nil,extend_head head]
    decide

/-- k and l count the methylenes preceding the returning alkene carbon
and the terminal pendant methyl respectively. -/
theorem profiles (k l d : Nat) :
    compareTable ((extend k returnTable).take (d+1)) ((extend l methyl).take (d+1)) =
      if d ≤ min k l then .eq else .gt := by
  by_cases short : l < k
  · let gap := k-(l+1)
    have eq : k = l+(gap+1) := by dsimp [gap]; omega
    rw [Nat.min_eq_right short.le,eq,extend_add]
    simpa only [show d < 1+l ↔ d ≤ l by omega] using observed (transfer (continues gap) l) d
  · let gap := l-k
    have eq : l = k+gap := by dsimp [gap]; omega
    rw [Nat.min_eq_left (by omega),eq,extend_add]
    simpa only [show d < 1+k ↔ d ≤ k by omega] using observed (transfer (fork_beats_chain gap) k) d

/-- For ring size R and pendant carbon count L, the ring wins at
sphere min(R,L+1). All earlier observations tie and the sign persists. -/
theorem physical {m : RawMolecule} {root} (ad : m.Admissible) (ring : Ring m root) (chain : AlkylGraphPath.Arm m root) :
    ∃ t r a, RingCoreCopies.occurrenceTree? m.withExplicitHydrogens (m.withExplicitHydrogens.atomCount+2)
      (canonicalCenterRoot root) = some t ∧ r ∈ children t ∧ a ∈ children t ∧
      (source r).atom = ring.first ∧ (source a).atom = chain.spacers.headD chain.tip ∧
      ∀ d, compareTable (nuclear m.withExplicitHydrogens d (forwardTree r))
        (nuclear m.withExplicitHydrogens d (forwardTree a)) =
        if d+1 < min (ring.spacers+2) (chain.spacers.length+2) then .eq else .gt := by
  obtain ⟨t,r,built,rm,ra,rows⟩ := EndocyclicDoubleReturn.rows ad ring
  obtain ⟨t',a,built',am,aa,shape⟩ := AlkylGraphPath.realized ad (listGet?_eq_some_implies_lt _ _ _ ring.rootCarbon) chain
  have same := Option.some.inj (built.symm.trans built')
  subst t'
  refine ⟨t,r,a,built,rm,am,ra,aa,?_⟩
  intro d
  rw [rows,AlkylCutLength.rows shape]
  change compareTable ((extend ring.spacers returnTable).take _) ((extend chain.spacers.length methyl).take _) = _
  rw [profiles]
  have early : d ≤ min ring.spacers chain.spacers.length ↔ d+1 < min (ring.spacers+2) (chain.spacers.length+2) := by
    simp only [le_min_iff,lt_min_iff]; omega
  simp only [early]

end EndocyclicFreshOrder
assert_kernel_only EndocyclicFreshOrder.physical

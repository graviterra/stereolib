import PartnerHydrogenInventory

/-! Address the hydrogens belonging to each physical site of the ring
family, independent of bond list order. -/
namespace PartnerHydrogenInventory
open TetraStereo.OneCenter RawMolecule PartnerRingTopology PartnerDepth.Molecules
open private Block.counts from PartnerHydrogenInventory

/-- Bond list obtained directly from the molecular count table. -/
def allocated : Nat → Nat → List Nat → List RawBond
  | _,_,[] => []
  | owner,base,k::ks => batch owner base k ++ allocated (owner+1) (base+k) ks

def counts (n : Nat) (once high : Bool) := (blocks n once high).flatMap Block.counts

private theorem emitted_range (f : Nat → Nat) (len owner base : Nat) :
    emitted f (List.range' owner len) base =
      allocated owner base ((List.range' owner len).map f) := by
  induction len generalizing owner base with
  | zero => rfl
  | succ n ih => simp [List.range'_succ,emitted,allocated,ih]

/-- Full heavy and hydrogen bond inventory derived from n and the two
written switches. No hydrogen counts are taken from the generated graph. -/
theorem family_bonds (n : Nat) (once high : Bool) :
    let m := skeleton n once high
    m.withExplicitHydrogens.bonds.Perm
      (m.bonds ++ allocated 0 (8*n+35) (counts n once high)) := by
  have h := expansion_bonds (skeleton n once high)
  rw [List.range_eq_range',emitted_range,← List.range_eq_range',all_counts,(heavy_counts ..).1] at h
  exact h

private theorem batch_targets (v base k : Nat) :
    (batch v base k).map RawBond.target = List.range' base k := by
  simp [batch,List.map_map,Function.comp_def,List.range'_eq_map_range]

theorem allocated_targets (vs : List Nat) (owner base : Nat) :
    (allocated owner base vs).map RawBond.target = List.range' base vs.sum := by
  induction vs generalizing owner base with
  | nil => rfl
  | cons k ks ih => simp [allocated,batch_targets,ih,List.range'_append_1]

/-- Hydrogen expansion preserves the equality of atom and bond counts in
this connected one-ring scaffold. Double bonds count as one graph edge. -/
theorem expanded_bond_count (n : Nat) (once high : Bool) :
    (molecularGraph n once high).bonds.length = 24*n+85 := by
  have h := (family_bonds n once high).length_eq
  have targets := congrArg List.length (allocated_targets (counts n once high) 0 (8*n+35))
  have total := hydrogen_total n once high
  rw [all_counts] at total
  simp only [List.length_map,List.length_range'] at targets
  rw [List.length_append,(heavy_counts n once high).2,targets] at h
  change (counts n once high).sum = _ at total
  rw [total] at h
  change (skeleton n once high).withExplicitHydrogens.bonds.length = _
  omega

private theorem batch_sources (src base k query : Nat) :
    (batch src base k).filter (fun e => e.source == query) =
      if src = query then batch src base k else [] := by
  by_cases eq : src = query <;> simp [batch,List.filter_map,Function.comp_def,eq]

private theorem earlier_owner (ks : List Nat) (owner base v : Nat) (old : v < owner) :
    (allocated owner base ks).filter (fun e => e.source == v) = [] := by
  induction ks generalizing owner base with
  | nil => rfl
  | cons k ks ih => simp [allocated,batch_sources,show owner ≠ v by omega,ih _ _ (by omega : v < owner+1)]

/-- Exact ordered targets for an owner, with no gaps and no extras. -/
theorem owner_batch (ks : List Nat) (owner base j : Nat) (bound : j < ks.length) :
    (allocated owner base ks).filter (fun e => e.source == owner+j) =
      batch (owner+j) (base+(ks.take j).sum) (ks.getD j 0) := by
  induction ks generalizing owner base j with
  | nil => simp at bound
  | cons k ks ih =>
    cases j with
    | zero => simp [allocated,batch_sources,earlier_owner]
    | succ j =>
      have rest : j < ks.length := by simpa using bound
      have eq : owner+(j+1) = owner+1+j := by omega
      rw [allocated,List.filter_append,batch_sources,if_neg (by omega),List.nil_append,eq,
        ih _ _ _ rest]
      simp [Nat.add_assoc]

private theorem source_bounds (n : Nat) (once high : Bool) (e : RawBond)
    (mem : e ∈ (skeleton n once high).bonds) :
    e.source < 8*n+35 ∧ e.target < 8*n+35 := by
  cases e with
  | mk a b k =>
    rw [heavy_bonds] at mem
    simp only [segments,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.flatMap_cons,
      List.flatMap_nil,in_segment,RawBond.mk.injEq,Option.some.injEq,reduceCtorEq] at mem
    change a < 8*n+35 ∧ b < 8*n+35
    rcases mem with h|h|h|h|h|h|h|h|h <;> grind

/-- Filter the actual expanded bonds for the new hydrogens of an original
atom. Their physical indices start after the hydrogens of all preceding
owners. The equality is up to permutation because the materializer splices
bonds into the molecule's written order. -/
theorem local_hydrogens (n : Nat) (once high : Bool) (v : Nat) (old : v < 8*n+35) :
    let hs := counts n once high
    let first := 8*n+35+(hs.take v).sum
    ((molecularGraph n once high).bonds.filter (fun e => e.source == v && 8*n+35 ≤ e.target)).Perm
      (batch v first (hs.getD v 0)) := by
  let base := 8*n+35
  let hs := counts n once high
  have oldFree : ((skeleton n once high).bonds.filter (fun e => e.source == v && base ≤ e.target)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have lt := (source_bounds _ _ _ _ he).2
    simp [base,show ¬8*n+35 ≤ e.target by omega]
  have same : (allocated 0 base hs).filter (fun e => e.source == v && base ≤ e.target) =
      (allocated 0 base hs).filter (fun e => e.source == v) := by
    apply List.filter_congr
    intro e he
    have mem : e.target ∈ (allocated 0 base hs).map RawBond.target := List.mem_map.mpr ⟨e,he,rfl⟩
    rw [allocated_targets,List.mem_range'_1] at mem
    simp [mem.1]
  have len : hs.length = base := by
    have h := congrArg List.length (all_counts n once high).symm
    simpa only [List.length_map,List.length_range,(heavy_counts n once high).1,hs,counts,base] using h
  have localH := owner_batch hs 0 base v (by omega)
  have perm := (family_bonds n once high).filter (fun e => e.source == v && base ≤ e.target)
  rw [List.filter_append,oldFree,List.nil_append,same] at perm
  simp only [Nat.zero_add] at localH
  rw [localH] at perm
  exact perm

/-- Replay the production child expansion for every oriented heavy edge.
Each expected hydrogen must appear once, as a real occurrence with the
right history and atomic number, and its own expansion must be empty. -/
def replay : IO Unit := do
  for n in [0,1,2,3,5,8] do
    let mut sites := 0
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let heavy := skeleton n once high
        let schedule := counts n once high
        let mut next := heavy.atomCount
        for v in List.range heavy.atomCount do
          let count := schedule.getD v 0
          for parent in heavy.writtenNeighbors v do
            let node : CanonicalBranchNode := ⟨v,parent,[v,parent],.realAtom⟩
            let observed := (m.canonicalChildren node).filter fun q => heavy.atomCount ≤ q.atom
            let expected := (List.range' next count).map fun h =>
              (⟨h,v,[h,v,parent],.realAtom⟩ : CanonicalBranchNode)
            unless decide (observed.Perm expected) && observed.all (fun q =>
                m.atomZAt q.atom == 1 && (m.canonicalChildren q).isEmpty) do
              throw (IO.userError s!"hydrogen occurrence mismatch at n={n}, once={once}, high={high}, {parent} → {v}")
            sites := sites + 1
          next := next + count
        unless next == m.atomCount do throw (IO.userError "incomplete hydrogen coverage")
    IO.println s!"n={n}, four molecules, {sites} oriented heavy edges checked"

end PartnerHydrogenInventory
assert_kernel_only PartnerHydrogenInventory.expanded_bond_count
assert_kernel_only PartnerHydrogenInventory.family_bonds
assert_kernel_only PartnerHydrogenInventory.local_hydrogens
assert_kernel_only PartnerHydrogenInventory.allocated_targets

#eval PartnerHydrogenInventory.replay

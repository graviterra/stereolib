import RingOpeningDonor
import PartnerRootTotal

/-! Exact bond and hydrogen inventory of the methyl-capped opening. -/
namespace CappedBondInventory
open TetraStereo.OneCenter RawMolecule PartnerHydrogenInventory
open private emitted_range from PartnerHydrogenChildren

private abbrev single (a b : Nat) : RawBond := ⟨a,b,.single⟩
private def keep (a b : Nat) (e : RawBond) :=
  !((e.source == a && e.target == b) || (e.source == b && e.target == a))

def core (m : RawMolecule) (a b : Nat) : RawMolecule :=
  {m with
    atoms := m.atoms ++ [.aliphatic .C,.aliphatic .C]
    bonds := m.bonds.filter (keep a b) ++ [single a m.atomCount,single b (m.atomCount+1)]}

theorem expanded (m : RawMolecule) (a b : Nat) :
    RingOpeningDonor.cutAndCap m a b = (core m a b).withExplicitHydrogens := rfl

private theorem split_bond {m : RawMolecule} {a b : Nat} (unique : m.BondRecordsUnique)
    (edge : single a b ∈ m.bonds) :
    m.bonds.Perm (single a b :: m.bonds.filter (keep a b)) := by
  have perm := List.perm_cons_erase edge
  have nd := (perm.map RawBond.edgeKey).nodup_iff.mp unique
  have apart := (List.nodup_cons.mp nd).1
  have untouched : (m.bonds.erase (single a b)).filter (keep a b) = _ :=
    List.filter_eq_self.mpr (fun e he => by
      have different : e.edgeKey ≠ (single a b).edgeKey := fun eq =>
        apart (eq ▸ List.mem_map_of_mem (f := RawBond.edgeKey) he)
      simp only [keep,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_imp,beq_iff_eq,
        beq_eq_false_iff_ne]
      constructor <;> intro h k <;> apply different <;> simp [RawBond.edgeKey,h,k, Nat.min_comm,Nat.max_comm])
  have left := perm.filter (keep a b)
  simp only [List.filter_cons,keep,single,beq_self_eq_true,Bool.and_self,Bool.true_or,Bool.not_true,
    Bool.false_eq_true,ite_false] at left
  exact perm.trans (List.Perm.cons _ (by simpa only [untouched] using left.symm))

private theorem size_core (m : RawMolecule) (a b : Nat) :
    (core m a b).atomCount = m.atomCount+2 := by simp [core,atomCount]

private theorem used_old {m : RawMolecule} {a b v : Nat} (admit : m.Admissible)
    (edge : single a b ∈ m.bonds) (old : v < m.atomCount) :
    (core m a b).incidentBondOrderSum v = m.incidentBondOrderSum v := by
  have endpoints := admit.1 _ edge
  change a < m.atomCount ∧ b < m.atomCount ∧ a ≠ b at endpoints
  have count := ((split_bond admit.2 edge).map (incidentContributionAt v)).sum_eq
  simp only [incidentBondOrderSum_eq_incidentContributionAt_sum,core,List.map_append,List.map_cons,
    List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at count ⊢
  rw [count]
  simp [incidentContributionAt, ParsedBondKind.order, show m.atomCount ≠ v by omega,
    show m.atomCount+1 ≠ v by omega]
  split_ifs <;> omega

private theorem used_cap {m : RawMolecule} {a b : Nat} (well : m.WellFormed)
    (edge : single a b ∈ m.bonds) {v : Nat} (cap : v = m.atomCount ∨ v = m.atomCount+1) :
    (core m a b).incidentBondOrderSum v = 1 := by
  have ends := well _ edge
  change a < m.atomCount ∧ b < m.atomCount ∧ a ≠ b at ends
  let old := m.bonds.filter (keep a b)
  have zero : (old.map (incidentContributionAt v)).sum = 0 := by
    apply List.sum_eq_zero_iff.mpr
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    have valid := well _ (List.mem_filter.mp he).1
    unfold BondEndpointsOK at valid
    simp [incidentContributionAt,show e.source ≠ v by omega,show e.target ≠ v by omega]
  rw [incidentBondOrderSum_eq_incidentContributionAt_sum]
  change ((old ++ _).map _).sum = 1
  rw [List.map_append,List.sum_append,zero]
  rcases cap with rfl|rfl <;> simp [incidentContributionAt,ParsedBondKind.order] <;> grind

theorem hydrogen_old {m : RawMolecule} {a b v : Nat} (admit : m.Admissible)
    (edge : single a b ∈ m.bonds) (old : v < m.atomCount) :
    (core m a b).hydrogenCountAt v = m.hydrogenCountAt v := by
  have lookup : (core m a b).atomAt? v = m.atomAt? v := by
    simp [core,atomAt?,listGet?_eq_getElem?,List.getElem?_append_left (show v < m.atoms.length from old)]
  simp only [hydrogenCountAt,lookup,used_old admit edge old]

private theorem hydrogen_caps {m : RawMolecule} {a b : Nat} (well : m.WellFormed)
    (edge : single a b ∈ m.bonds) {v : Nat} (cap : v = m.atomCount ∨ v = m.atomCount+1) :
    (core m a b).hydrogenCountAt v = 3 := by
  have lookup : (core m a b).atomAt? v = some (.aliphatic .C) := by
    rcases cap with rfl|rfl <;> simp [core,atomAt?,listGet?_eq_getElem?,atomCount]
  simp only [hydrogenCountAt,lookup,used_cap well edge cap]
  rfl

def schedule (m : RawMolecule) := (List.range m.atomCount).map m.hydrogenCountAt

/-- Every original owner retains its hydrogen count; the two new carbon
owners each receive three hydrogens at the end of the schedule. -/
theorem schedule_core {m : RawMolecule} {a b : Nat} (admit : m.Admissible) (edge : single a b ∈ m.bonds) :
    schedule (core m a b) = schedule m ++ [3,3] := by
  have old : (List.range m.atomCount).map (core m a b).hydrogenCountAt = schedule m :=
    List.map_congr_left (fun v hv => hydrogen_old admit edge (List.mem_range.mp hv))
  simp [schedule,size_core,List.range_succ,old,hydrogen_caps admit.1 edge (Or.inl rfl),
    hydrogen_caps admit.1 edge (Or.inr rfl)]

private theorem allocated_append (xs ys : List Nat) (p q : Nat) :
    allocated p q (xs++ys) = allocated p q xs ++ allocated (p+xs.length) (q+xs.sum) ys := by
  induction xs generalizing p q with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,allocated,ih,List.length_cons,List.sum_cons,List.append_assoc]
    rw [show p+1+xs.length = p+(xs.length+1) by omega, Nat.add_assoc q x xs.sum]

/-- All expanded records including the cap attachments and the six cap
hydrogens. Generated hydrogen IDs of original owners start two indices later. -/
theorem bonds {m : RawMolecule} {a b : Nat} (admit : m.Admissible) (edge : single a b ∈ m.bonds) :
    let k := m.atomCount
    let endH := k+2+(schedule m).sum
    (RingOpeningDonor.cutAndCap m a b).bonds.Perm
      ((core m a b).bonds ++ allocated 0 (k+2) (schedule m) ++ batch k endH 3 ++ batch (k+1) (endH+3) 3) := by
  intro k endH
  rw [expanded]
  have h := expansion_bonds (core m a b)
  rw [List.range_eq_range',emitted_range,← List.range_eq_range'] at h
  change List.Perm _ ((core m a b).bonds ++ allocated 0 (core m a b).atomCount (schedule (core m a b))) at h
  rw [schedule_core admit edge,size_core,allocated_append] at h
  simpa [k,endH,allocated,schedule,List.append_assoc] using h

/-- Old heavy-atom IDs are fixed. Each materialized hydrogen from an
original owner moves by two, past the newly inserted cap carbons. -/
def embed (k i : Nat) := if i < k then i else i+2

def relabel (f : Nat → Nat) (e : RawBond) : RawBond := ⟨f e.source,f e.target,e.kind⟩

private theorem lift_allocated {k a b : Nat} (ha : a < k) (hb : b < k)
    (xs : List Nat) (p q : Nat) (owners : p+xs.length ≤ k) (fresh : k ≤ q) :
    (((allocated p q xs).filter (keep a b)).map (relabel (embed k))) = allocated p (q+2) xs := by
  induction xs generalizing p q with
  | nil => rfl
  | cons x xs ih =>
    have src : p < k := by simp at owners; omega
    have batch_ok : ((batch p q x).filter (keep a b)).map (relabel (embed k)) = batch p (q+2) x := by
      have all : (batch p q x).filter (keep a b) = batch p q x := by
        apply List.filter_eq_self.mpr
        intro e he
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
        simp [keep,show q+j ≠ a by omega,show q+j ≠ b by omega]
      rw [all]
      simp only [batch,List.map_map]
      apply List.map_congr_left
      intro j _
      simp [relabel,embed,src,show ¬q+j < k by omega,show q+j+2 = q+2+j by omega]
    simp only [allocated,List.filter_append,List.map_append,batch_ok]
    rw [ih (p+1) (q+x) (by simp at owners; omega) (by omega),show q+x+2 = q+2+x by omega]

/-- Complete edit of the already hydrogen-expanded molecule, including
both cap attachments, the six new C–H bonds and every surviving old bond. -/
theorem expanded_edit {m : RawMolecule} {a b : Nat} (admit : m.Admissible) (edge : single a b ∈ m.bonds) :
    let k := m.atomCount
    let endH := k+2+(schedule m).sum
    (RingOpeningDonor.cutAndCap m a b).bonds.Perm
      (((m.withExplicitHydrogens.bonds.filter (keep a b)).map (relabel (embed k))) ++
        [single a k,single b (k+1)] ++ batch k endH 3 ++ batch (k+1) (endH+3) 3) := by
  intro k endH
  have ends := admit.1 _ edge
  change a < k ∧ b < k ∧ a ≠ b at ends
  have before := expansion_bonds m
  rw [List.range_eq_range',emitted_range,← List.range_eq_range'] at before
  change m.withExplicitHydrogens.bonds.Perm (m.bonds ++ allocated 0 k (schedule m)) at before
  have transported := (before.filter (keep a b)).map (relabel (embed k))
  have heavy : ((m.bonds.filter (keep a b)).map (relabel (embed k))) = m.bonds.filter (keep a b) := by
    apply List.map_congr_left (g := id) (l := m.bonds.filter (keep a b)) _ |>.trans (List.map_id ..)
    intro e he
    obtain ⟨l,r,ne⟩ := admit.1 e (List.mem_filter.mp he).1
    cases e
    simp_all [relabel,embed,k]
  rw [List.filter_append,List.map_append,heavy,lift_allocated ends.1 ends.2.1 _ 0 k
    (by simp [schedule,k]) (by rfl)] at transported
  have h := bonds admit edge
  change List.Perm _ (((m.bonds.filter (keep a b) ++ [single a k,single b (k+1)]) ++ _) ++ _ ++ _) at h
  apply h.trans
  apply List.Perm.append_right
  apply List.Perm.append_right
  apply List.Perm.trans _ (transported.symm.append_right [single a k,single b (k+1)])
  simp only [List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

end CappedBondInventory
assert_kernel_only CappedBondInventory.hydrogen_old
assert_kernel_only CappedBondInventory.schedule_core
assert_kernel_only CappedBondInventory.bonds
assert_kernel_only CappedBondInventory.expanded_edit

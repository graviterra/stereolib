import PartnerMatchedFork

/-! Assemble complete Rule 1a profiles from unordered physical child inventories. -/
namespace PartnerPhysicalFork
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand RingDonorCentroid
open PartnerLocalPrefix PartnerSortedContexts
open private source children from TetraStereo.Engine.RingAlkeneAuxiliary
open private stack singleton from TetraStereo.Engine.RingRationalLigand
open private mapM_perm from TetraStereo.Engine.RingActivePairs
open private stack_perm from PartnerCopyCorridor
open private readSide from PartnerComponentTotal

/-- The same addressed key explains every finite observation of a physical component. -/
def Realizes (m : RawMolecule) (t : CanonicalSourceTree) (rows : Table) : Prop :=
  ∀ depth, observe? m depth t = some (rows.take depth)

theorem of_key {m t fuel depth back k} (read : readSide m fuel depth back t = some k) :
    Realizes m t (table k) := prefix_of_component read

theorem unique {m t a b} (ha : Realizes m t a) (hb : Realizes m t b) : a = b := by
  have eq := Option.some.inj ((ha (max a.length b.length)).symm.trans (hb _))
  simpa only [List.take_of_length_le (Nat.le_max_left ..),List.take_of_length_le (Nat.le_max_right ..)] using eq

private theorem child_rows {m ts rs} (hs : List.Forall₂ (Realizes m) ts rs) (d : Nat) :
    ts.mapM (observe? m d) = some (rs.map (List.take d)) := by
  induction hs with
  | nil => rfl
  | cons h _ ih => simp [List.mapM_cons,h d,ih]

theorem assemble {m t z ts rs} (label : (m.canonicalRule1aLabelAuthoritative? (source t)).map canonicalLabelValue = some z)
    (inventory : (children t).Perm ts) (keys : List.Forall₂ (Realizes m) ts rs) :
    Realizes m t (stack z rs) := by
  intro d
  cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero => rw [observe?,label]; rfl
    | succ d =>
      obtain ⟨arr,seen,perm⟩ := mapM_perm inventory (child_rows keys (d+1))
      rw [observe?,label,stack_take]
      simp only [bind,pure,Option.bind_some,Nat.add_one_ne_zero,↓reduceIte,seen]
      rw [stack_perm perm]

end PartnerPhysicalFork
assert_kernel_only PartnerPhysicalFork.assemble
assert_kernel_only PartnerPhysicalFork.unique

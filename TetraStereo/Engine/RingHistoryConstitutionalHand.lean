import TetraStereo.Examples.RingDeepHistoryComparison
import TetraStereo.Engine.RingOccurrenceHandParity

/-! Determine tetrahedral occurrence hands using the raw bonds, isotope records,
path of entry and geometry. The root and inward-pointing directions use the
same calculation. The test can leave a constitutional tie for later rules. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingHistoryConstitutionalHand
open OneCenter CertifiedLocalizedCIPInput LocalizedGenericMarkedRecalculation
open LocalizedChemicalRing (Input)
open RingActivePairs (Arm Site)
open RingNestedActivePair (Frame)
open RingAtomicFramePriority (slotId)
open RingAtomicNeighborOrder (neighbors)
open Examples.DecalinAuxiliary (history advance child_history)
open RingRetainedChemicalTrace (Word)
open RingOccurrenceHandParity (labels)
open RingStereoSiblingPass (order legal_order)
open private frame_perm from TetraStereo.Examples.DecalinFrames
open private lift_row from TetraStereo.Examples.AntipodalCyclohexaneHands
open private state from TetraStereo.Engine.RingOccurrenceHandParity
open private head_and_kind from TetraStereo.Examples.DecalinAuxiliary

def word? (m : RawMolecule) (path : List Nat) (ligand : Nat) :=
  RingDeepHistoryPathOrder.word? m path (advance path ligand)

/-- The empty list is below every successful molecular word. The admission
test below independently checks that every key is present before publishing. -/
private def word (m : RawMolecule) (path : List Nat) (ligand : Nat) : List Word :=
  (word? m path ligand).getD []

def order? (m : RawMolecule) (path : List Nat) : Option (List Nat) := do
  let id ← path.head?
  let ns := neighbors m id
  guard (id ∉ path.tail ∧ ns.length = 4)
  guard (ns.all fun n => (word? m path n).isSome)
  let key := word m path
  let ranked := order key ns
  guard ((ranked.map key).Nodup)
  return ranked

/-- A checked descending row gives the exact output, independent of the
enumeration used to sort the four neighbours. -/
theorem order_of_row {m : RawMolecule} {id : Nat} {past row : List Nat}
    (fresh : id ∉ past) (width : row.length = 4) (perm : row.Perm (neighbors m id))
    (known : ∀ n ∈ row, (word? m (id::past) n).isSome = true)
    (strict : (row.map (fun n => (word? m (id::past) n).getD [])).Pairwise (· > ·)) :
    order? m (id::past) = some row := by
  let w := word m (id::past)
  change (row.map w).Pairwise (· > ·) at strict
  have canonical := legal_order w (neighbors m id)
  have eqn : order w (neighbors m id) = row := by
    have descending := List.pairwise_map.mp strict
    have nodup : (row.map w).Nodup := strict.imp (fun h => ne_of_gt h)
    have inject := (List.nodup_map_iff_inj_on (perm.nodup_iff.mpr (by
      exact (legal_order _ _).perm.nodup_iff.mpr (List.nodup_range.filter _)))).mp nodup
    exact List.Perm.eq_of_pairwise (fun x y hx hy xy yx => inject x
      (perm.mem_iff.mpr (canonical.perm.mem_iff.mp hx)) y hy (le_antisymm yx xy))
      (List.pairwise_map.mp canonical.descending) (descending.imp le_of_lt) (canonical.perm.trans perm.symm)
  have all (n) (hn : n ∈ neighbors m id) := known n (perm.mem_iff.mpr hn)
  have distinct := strict.imp (fun h => ne_of_gt h)
  change (row.map w).Nodup at distinct
  change order (word m (id::past)) (neighbors m id) = row at eqn
  change (row.map (word m (id::past))).Nodup at distinct
  simp [order?,fresh,←perm.length_eq,width,eqn,distinct,guard]
  rw [if_pos all]
  rfl

theorem slot_word {i : Input} {q : Site i} (fr : Frame i q) (k : RingActivePairReport.Slot) :
    word? i.molecule (history q) (slotId fr k) = some (RingFullPathConstitution.word fr k) := by
  obtain ⟨real,current⟩ := (i.certified.localizedOccurrenceDescriptorCenter?_eq_some_iff q fr.center).mp fr.recognized
  have member : fr.arm k ∈ i.certified.executableLocalizedRerootChildren (⟨q,none⟩ : Arm i) := List.get_mem ..
  obtain ⟨a,found,move⟩ := child_history real current member
  have seen := RingAtomicFramePriority.slot_current fr k
  change (fr.arm k).occurrence.val.node.current? = _ at seen
  cases Option.some.inj (found.symm.trans seen)
  have id := RingAtomicFramePriority.slotNeighbor_val fr k
  change _ = slotId fr k at id
  unfold word? RingDeepHistoryPathOrder.word?
  rw [←id,←move]
  exact congrArg (Option.map RingRetainedChemicalPreorder.orderWord)
    (Examples.RingDeepHistoryComparison.direction_key (fr.direction k))

/-- Exact coverage at a real tetrahedral frame, including all closure and isotope
comparisons. No reader, ligand order or proposed hand is an input to the test. -/
theorem order_domain {i : Input} {q : Site i} (fr : Frame i q) :
    (order? i.molecule (history q)).isSome = true ↔
      Function.Injective (RingFullPathConstitution.word fr) := by
  obtain ⟨real,current⟩ := (i.certified.localizedOccurrenceDescriptorCenter?_eq_some_iff q fr.center).mp fr.recognized
  obtain ⟨past,path,kind⟩ := head_and_kind q current
  let ns := neighbors i.molecule fr.center.val.val
  have perm : ((List.finRange 4).map (slotId fr)).Perm ns := frame_perm fr
  have width : ns.length = 4 := by simpa using perm.length_eq.symm
  have fresh := kind.mp real
  have known : ns.all (fun n => (word? i.molecule (history q) n).isSome) = true := by
    apply List.all_eq_true.mpr
    intro n hn
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hn)
    simp [slot_word]
  let w := word i.molecule (history q)
  have matchKey (k) : w (slotId fr k) = RingFullPathConstitution.word fr k := by simp [w,word,slot_word]
  have rearranged := ((legal_order w ns).perm.trans perm.symm).map w
  rw [List.map_map] at rearranged
  have nd := rearranged.nodup_iff.trans (List.nodup_map_iff_inj_on (List.nodup_finRange 4))
  simp only [Function.comp_def,matchKey,List.mem_finRange,forall_true_left] at nd
  unfold order?
  rw [show (history q).head? = some fr.center.val.val by rw [path]; rfl]
  change (do
    guard (fr.center.val.val ∉ (history q).tail ∧ ns.length = 4)
    guard (ns.all fun n => (word? i.molecule (history q) n).isSome)
    guard (((order w ns).map w).Nodup)
    pure (order w ns) : Option (List Nat)).isSome = true ↔ _
  have ok : fr.center.val.val ∉ (history q).tail := by simpa only [path,List.tail_cons] using fresh
  by_cases strict : Function.Injective (RingFullPathConstitution.word fr)
  · have yes := nd.mpr (fun _ _ eq => strict eq)
    simp [guard,ok,width,known,yes,strict]
  · have no : ¬ ((order w ns).map w).Nodup := fun h => strict (fun _ _ => nd.mp h _ _)
    simp [guard,ok,width,known,no,strict]

/-- The sorted raw atoms give the actual auxiliary publication in both geometries. -/
theorem occurrence {i : Input} {q : Site i} (ok : LocalizedChemicalRing.coordinatesAdmitted i = true)
    {row : List Nat} (hit : order? i.molecule (history q) = some row) :
    ∃ h, readback? (RingWrittenPHReadings.geometry i.spatial) row = some h ∧
      RingChemicalGraphProof.state i q = some (some (labels h)) := by
  let a := RingAllLigandTwoShell.siteAtom i q
  have current := RingAllLigandTwoShell.site_current i q
  obtain ⟨past,path,kind⟩ := head_and_kind q current
  let ns := neighbors i.molecule a.val
  let w := word i.molecule (history q)
  unfold order? at hit
  rw [show (history q).head? = some a.val by rw [path]; rfl] at hit
  simp only [Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at hit
  obtain ⟨_,shape,_,_,_,unique,out⟩ := hit
  have valid : a.val ∉ past ∧ ns.length = 4 := by simpa [guard,path,ns] using shape
  have deg := (RingAtomicNeighborOrder.degree_eq i a).trans valid.2
  let c : i.certified.TetrahedralCenter := ⟨a,(i.certified.moleculeGraph.mem_tetrahedralCenterSet a).mpr deg⟩
  obtain ⟨fr,_⟩ := RingGroupedGeometry.frame_exists ((i.certified.localizedOccurrenceDescriptorCenter?_eq_some_iff q c).mpr ⟨kind.mpr valid.1,current⟩)
  have center := (i.certified.localizedOccurrenceDescriptorCenter?_eq_some_iff q fr.center).mp fr.recognized
  have full := frame_perm fr
  rw [Option.some.inj (center.2.symm.trans current)] at full
  cases Option.some.inj out
  have sorted := legal_order w ns
  obtain ⟨xs,ids,perm⟩ := lift_row (slotId fr) (sorted.perm.trans full.symm)
  have nodup : ((order w ns).map w).Nodup := by simpa [guard] using unique
  have aligned : (order w ns).map w = xs.map (RingFullPathConstitution.word fr) := by
    rw [ids,List.map_map]
    simp [Function.comp_def,w,word,slot_word]
  rw [aligned] at nodup
  have inj := (List.nodup_map_iff_inj_on (List.nodup_finRange 4)).mp
    ((perm.map (RingFullPathConstitution.word fr)).nodup_iff.mp nodup)
  have cert : RingConstitutionalHand.DescendingFrame fr (order w ns) :=
    ⟨xs,fun u v => inj u (List.mem_finRange _) v (List.mem_finRange _),
      ⟨perm,aligned ▸ sorted.descending⟩,ids.symm⟩
  have calibrated := RingGroupedGeometry.calibrated ok fr xs perm
  rw [show fr.atoms xs = order w ns from ids.symm,RingWrittenPHReadings.inputGeometry_eq] at calibrated
  obtain ⟨h,read⟩ := Option.isSome_iff_exists.mp calibrated
  refine ⟨h,read,?_⟩
  simpa only [RingWrittenPHReadings.inputGeometry_eq,read,Option.map_some] using state ok cert.ranked

/-- Whole raw request when all requested roots separate by the constitutional
rules. Other stereocentres in the molecule may need arbitrary later rules. -/
theorem raw {i : Input} (ok : LocalizedChemicalRing.coordinatesAdmitted i = true)
    (closed : RingHydrogenCompletion.plan i.molecule = []) (ids : List Nat)
    (bounds : ∀ id ∈ ids, id < i.molecule.atomCount)
    (covered : ∀ id ∈ ids, (order? i.molecule [id]).isSome = true) :
    RingHydrogenReport.fromRaw? i.molecule i.spatial ids = some (ids.map fun id =>
      (id,((order? i.molecule [id]).bind (readback? (RingWrittenPHReadings.geometry i.spatial))).map labels)) := by
  apply RingHydrogenSpelling.raw_of_root_labels i _ closed ok ids bounds
  intro a ha
  obtain ⟨row,sorted⟩ := Option.isSome_iff_exists.mp (covered a.val ha)
  obtain ⟨h,read,cell⟩ := occurrence (q := RingGroupedReport.origin i a) ok sorted
  rw [RingChemicalGraphProof.root,RingEligibleGraph.root_exact _ (RingChemicalGraphProof.skips i),← RingChemicalGraphProof.state]
  simpa only [sorted,Option.bind_some,read,Option.map_some] using cell

end TetraStereo.Engine.RingHistoryConstitutionalHand
assert_kernel_only TetraStereo.Engine.RingHistoryConstitutionalHand.order_domain
assert_kernel_only TetraStereo.Engine.RingHistoryConstitutionalHand.occurrence
assert_kernel_only TetraStereo.Engine.RingHistoryConstitutionalHand.raw

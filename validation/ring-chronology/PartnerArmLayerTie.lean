import PartnerConstitutionalTie

/-! The absent edge marks still yield one empty Rule 3 layer per sphere.
Arm exchange preserves the number of spheres of the actual sorted arms. -/
namespace PartnerArmLayerTie
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary RingOccurrenceTreeAgreement
open PartnerRingTopology PartnerArmExchange PartnerArmDonorRecords
open PartnerConstitutionalTie (node root_swap)
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private blanks sourceHeight merge_blanks from TetraStereo.Examples.CumuleneRingArmOccurrences
open private component? source children cut comparisonRoot? armWithDonors? armWithEdge? from TetraStereo.Engine.RingAlkeneAuxiliary
open private Valid layout valid_root from PartnerProjectedPaths
open private Fits fits_step root_fits zero_impossible from PartnerComponentTotal
open private RingComponentCensus.evaluate_list from TetraStereo.Engine.RingComponentCensus
open private bound from PartnerRingTopology

private theorem no_marks (m : RawMolecule) (fuel depth : Nat) (back t : CanonicalSourceTree) (key : CanonicalRule3Key)
    (read : component? m (fun _ => representedRule1bObservation)
      (fun _ _ _ => some none) fuel depth back t none = some key) : key.rule3 = blanks (sourceHeight t) := by
  induction fuel generalizing depth back t key with
  | zero => contradiction
  | succ d ih =>
    unfold component? at read
    obtain ⟨ks,readKids,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rk,_,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    have collect (xs : List CanonicalSourceTree) (ks : List CanonicalRule3Key)
        (ok : xs.mapM (fun u => component? m (fun _ => representedRule1bObservation)
          (fun _ _ _ => some none) d (depth+1) (cut t u (some back)) u none) = some ks) :
        ks.map (·.rule3) = (xs.map sourceHeight).map blanks := by
      induction xs generalizing ks with
      | nil => cases ok; rfl
      | cons u us rest =>
        rw [List.mapM_cons] at ok
        obtain ⟨q,one,tmp⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨qs,etc,done⟩ := Option.bind_eq_some_iff.mp tmp
        cases done
        simp only [List.map_cons,rest _ etc,ih _ _ _ _ one]
    have proj := collect _ _ readKids
    have perm := (sortCanonicalRule3Keys_perm ks).map (·.rule3)
    rw [proj] at perm
    change [] :: mergeNatObserved _ = _
    rw [merge_blanks _ _ perm]
    obtain ⟨p,cs⟩ := t
    simp [sourceHeight,evaluate,RingComponentCensus.evaluate_list,blanks,List.replicate_succ,children]

private def height (m : RawMolecule) : Nat → CanonicalBranchNode → Nat
  | 0,_ => 0
  | d+1,p => (((m.canonicalChildren p).map (height m d) : List Nat) : Multiset Nat).sup + 1

private theorem measured_height {m : RawMolecule} {t : CanonicalSourceTree} (valid : Valid m t)
    {d} (fit : Fits d t) : sourceHeight t = height m d (source t) := by
  induction d generalizing t with
  | zero => exact (zero_impossible _ fit).elim
  | succ d ih =>
    obtain ⟨row,kids⟩ := layout valid
    have h : (children t).map sourceHeight = (children t).map (fun u => height m d (source u)) :=
      List.map_congr_left (fun u hu => ih (kids u hu) (((fits_step _ _).mp fit).2 u hu))
    have perm : ((children t).map sourceHeight).Perm ((m.canonicalChildren (source t)).map (height m d)) := by
      rw [h]; simpa only [List.map_map,Function.comp_def] using row.map (height m d)
    have tree : sourceHeight t = (((children t).map sourceHeight : List Nat) : Multiset Nat).sup+1 := by
      cases t; simp [sourceHeight,evaluate,RingComponentCensus.evaluate_list,children]
    rw [tree,Multiset.coe_eq_coe.mpr perm]; rfl

private theorem exchanged_height (n : Nat) (once high : Bool) (d : Nat) (p : CanonicalBranchNode) :
    let m := molecularGraph n once high
    height m d (node n p) = height m d p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    dsimp only
    have h := ((PartnerConstitutionalTie.children n once high p).map (height (molecularGraph n once high) d))
    simp only [List.map_map,Function.comp_def,ih] at h
    simp only [height,Multiset.coe_eq_coe.mpr h]

private theorem profile {n once high root side layers ds}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some root)
    (read : armWithDonors? (molecularGraph n once high) (fun _ _ _ => some none) (start n side) root = some (layers,ds)) :
    let m := molecularGraph n once high
    layers = blanks (height m m.atomCount (canonicalRoot 0 (start n side))) := by
  let m := molecularGraph n once high
  obtain ⟨rid,rv⟩ := valid_root (PartnerRootTotal.admitted n once high).1 (bound n once high) built
  obtain ⟨k,armRead,done⟩ := Option.bind_eq_some_iff.mp read
  unfold armWithEdge? at armRead
  split at armRead <;> try contradiction
  rename_i t only
  have membership := List.mem_filter.mp (only ▸ List.mem_cons_self :
    t ∈ (children root).filter (fun t => (source t).atom == start n side && !(source t).forcedLeaf))
  obtain ⟨idU,real⟩ := Bool.and_eq_true_iff.mp membership.2
  have gen := (layout rv).1.mem_iff.mp (List.mem_map.mpr ⟨_,membership.1,rfl⟩)
  rw [rid] at gen
  have hist := m.canonicalChildren_history _ _ gen
  have parent := m.canonicalChildren_parent_eq _ _ gen
  have rootNode : source t = canonicalRoot 0 (start n side) := by
    generalize source t = p at hist parent idU real ⊢
    cases p with
    | mk id prev path tag => cases tag <;> simp_all [CanonicalBranchNode.forcedLeaf,canonicalRoot,canonicalCenterRoot]
  have fits := ((fits_step _ _).mp (root_fits (PartnerRootTotal.admitted n once high).1 (bound n once high) built)).2 t membership.1
  have got := measured_height ((layout rv).2 t membership.1) fits
  have rows := no_marks _ _ _ _ _ _ armRead
  cases done
  rw [rows,got,rootNode]

/-- Both complete reads succeed with precisely the same Rule 3 layers and
matching singleton donor addresses, on the same production tree. -/
theorem equal_layers (n : Nat) (once high : Bool) :
    let m := molecularGraph n once high
    ∃ root layers, comparisonRoot? m 0 = some root ∧ ∀ side,
      armWithDonors? m (fun _ _ _ => some none) (start n side) root =
        some (layers,[(List.replicate (n+4) 0,donorNode n side)]) := by
  intro m
  obtain ⟨root,l,hr,left⟩ := arm_record n once high false
  obtain ⟨t,r,ht,right⟩ := arm_record n once high true
  rw [hr] at ht; cases ht
  have eqL := profile hr left
  have eqR := profile hr right
  dsimp only at eqL eqR
  rw [← root_swap n,exchanged_height] at eqR
  refine ⟨root,l,hr,?_⟩
  intro side; cases side
  · exact left
  · rwa [eqL.trans eqR.symm]

end PartnerArmLayerTie
assert_kernel_only PartnerArmLayerTie.equal_layers

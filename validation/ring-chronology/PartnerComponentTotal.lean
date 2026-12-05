import PartnerRootTotal
import TetraStereo.Engine.RingInteriorCarbonRanks

/-! Fuel and stored-history certificates for every directed constitutional
component of a projected, authoritatively sorted occurrence tree. -/
namespace PartnerComponentTotal
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerRingTopology RingOccurrenceTreeAgreement RingDonorCentroid
open AuthoritativeCIPMoleculeCursorRanking AuthoritativeCIPCursorSupport
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private compiled model evaluate_ofList from TetraStereo.Engine.RingOccurrenceTreeAgreement
open private follow_reach from TetraStereo.Engine.RingInteriorCarbonRanks
open private incidentAt? from TetraStereo.Engine.RingAlkeneAuxiliary
open private restoreForest from TetraStereo.Engine.RingDonorCentroid
open private source children cut component? remoteDistance comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary

private def criterion (p : CanonicalBranchNode) (xs : Multiset (Nat → Prop)) : Nat → Prop
  | 0 => False
  | h+1 => p.atom ∈ p.history ∧ ∀ f ∈ xs, f h

private abbrev Fits (h : Nat) (t : CanonicalSourceTree) := evaluate criterion t h

private theorem zero_impossible (t) : ¬ Fits 0 t := by cases t; exact id

private theorem fits_step (h : Nat) (t : CanonicalSourceTree) :
    Fits (h+1) t ↔ (source t).atom ∈ (source t).history ∧ ∀ u ∈ children t, Fits h u := by
  obtain ⟨p,cs⟩ := t
  have forest := evaluate_ofList criterion cs.toList
  rw [restoreForest] at forest
  simp [Fits,evaluate,criterion,source,children,forest]

private theorem generated_fit {m : RawMolecule} {root} (well : m.WellFormed) (inside : root < m.atomCount)
    (d : Nat) {p} (gen : CanonicalCenterTreeNode m root p) {h} (pos : 0 < h)
    (budget : m.atomCount+2 ≤ p.history.length+h) : model m criterion d p h := by
  induction d generalizing p h with
  | zero =>
    cases h with
    | zero => omega
    | succ h => exact ⟨List.mem_of_head? gen.history_head,by simp⟩
  | succ d ih =>
    cases h with
    | zero => omega
    | succ h =>
      refine ⟨List.mem_of_head? gen.history_head,?_⟩
      intro f hf
      obtain ⟨q,mem,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hf)
      have live : p.forcedLeaf = false := by
        cases leaf : p.forcedLeaf <;> simp_all [canonicalChildren]
      have len := gen.real_history_length_le_atomCount inside well (real_of_forcedLeaf_eq_false live)
      exact ih (.child gen mem) (by omega) (by have := child_history_length mem; omega)

private theorem root_fits {m : RawMolecule} (well : m.WellFormed) {root t}
    (inside : root < m.atomCount) (read : comparisonRoot? m root = some t) : Fits (m.atomCount+1) t := by
  obtain ⟨k,built,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨src,tree,eq⟩ := compiled m criterion _ _ _ _ built
  by_cases done : k.complete = true
  · simp [done,tree] at rest
    subst t
    exact (congrFun eq _).mpr (generated_fit well inside _ .root (by omega) (by simp [canonicalCenterRoot]; omega))
  · simp [done,guard] at rest

private theorem projected_member (inside once : Nat → Nat → Bool) (p : CanonicalBranchNode)
    (cs : CanonicalSourceForest) (u : CanonicalSourceTree)
    (mem : u ∈ (RingCoreCopies.projectForest inside once p cs).toList) :
    ∃ v ∈ cs.toList, u = v ∨ u = RingCoreCopies.project inside once v := by
  cases cs with
  | nil => contradiction
  | cons v tail =>
    obtain ⟨n,kids⟩ := v
    have tailCase (ht : u ∈ (RingCoreCopies.projectForest inside once p tail).toList) :
        ∃ v ∈ (CanonicalSourceForest.cons (.node n kids) tail).toList,
            u = v ∨ u = RingCoreCopies.project inside once v := by
      obtain ⟨v,hv,eq⟩ := projected_member inside once p tail u ht
      exact ⟨v,List.mem_cons_of_mem _ hv,eq⟩
    simp only [RingCoreCopies.projectForest] at mem
    split at mem
    · rcases List.mem_cons.mp mem with first|rest
      · exact ⟨_,List.mem_cons_self,Or.inl first⟩
      · exact tailCase rest
    · split at mem
      · split at mem
        · exact tailCase mem
        · rcases List.mem_cons.mp mem with first|rest
          · exact ⟨_,List.mem_cons_self,Or.inl first⟩
          · exact tailCase rest
      · rcases List.mem_cons.mp mem with first|rest
        · exact ⟨_,List.mem_cons_self,Or.inr first⟩
        · exact tailCase rest
      · rcases List.mem_cons.mp mem with first|rest
        · exact ⟨_,List.mem_cons_self,Or.inl first⟩
        · exact tailCase rest
termination_by sizeOf cs

private theorem projection_fits (inside once) {h t} (fits : Fits h t) :
    Fits h (RingCoreCopies.project inside once t) := by
  induction h generalizing t with
  | zero => exact (zero_impossible _ fits).elim
  | succ h ih =>
    obtain ⟨p,cs⟩ := t
    have base := (fits_step _ _).mp fits
    apply (fits_step _ _).mpr
    refine ⟨base.1,?_⟩
    intro u hu
    obtain ⟨v,hv,same|projected⟩ := projected_member inside once p cs u hu
    · exact same ▸ base.2 v hv
    · exact projected ▸ ih (base.2 v hv)

private theorem later {a b t} (fits : Fits a t) (le : a ≤ b) : Fits b t := by
  induction a generalizing b t with
  | zero => exact (zero_impossible _ fits).elim
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      have f := (fits_step _ _).mp fits
      exact (fits_step _ _).mpr ⟨f.1,fun u mem => ih (f.2 u mem) (by omega)⟩

private theorem sides_fit {c dst : Cursor} (route : Reach c dst) {h b limit} (tree : Fits h c.tree)
    (back : ∀ t ∈ c.back, Fits b t) (order : h ≤ b) (budget : h+b ≤ limit) :
    ∀ s ∈ dst.sides, Fits limit s := by
  induction route generalizing h b with
  | here =>
    intro s mem
    rcases List.mem_append.mp mem with prev|child
    · exact later (back _ (by simpa using prev)) (by omega)
    · cases h with
      | zero => exact (zero_impossible _ tree).elim
      | succ h => exact later (((fits_step _ _).mp tree).2 s child) (by omega)
  | @step u dst c mem _ ih =>
    cases h with
    | zero => exact (zero_impossible _ tree).elim
    | succ h =>
      have f := (fits_step _ _).mp tree
      apply ih (h := h) (b := b+1) (f.2 u mem) _ (by omega) (by omega)
      intro t ht
      change t ∈ some (cut c.tree u c.back) at ht
      obtain rfl : cut c.tree u c.back = t := by simpa using ht
      apply (fits_step _ _).mpr
      refine ⟨f.1,?_⟩
      intro v hv
      simp only [cut,children,CanonicalSourceForest.toList_ofList] at hv
      rcases List.mem_append.mp hv with prev|sibling
      · exact back _ (by simpa using prev)
      · exact later (f.2 _ (List.mem_of_mem_erase sibling)) (by omega)

private abbrev readSide (m : RawMolecule) (fuel depth : Nat) (back t : CanonicalSourceTree) :=
  component? m remoteDistance (fun _ _ _ => some none) fuel depth back t none

private theorem read_fits (m : RawMolecule) (labels : MancudeRule1aSupported m) {fuel t}
    (fits : Fits fuel t) (depth : Nat) (back : CanonicalSourceTree) :
    ∃ k, readSide m fuel depth back t = some k := by
  induction fuel generalizing depth back t with
  | zero => exact (zero_impossible _ fits).elim
  | succ f ih =>
    have ok := (fits_step _ _).mp fits
    let p := source t
    obtain ⟨label,hl⟩ := canonicalRule1aLabelAuthoritative?_exists m labels p
    have hd : ∃ d, remoteDistance depth p = some d := by
      have index := Rule1bRepresentedAtomObservation.firstNatIndex?_eq_some_of_mem p.atom
        (List.mem_reverse.mpr ok.1)
      cases tag : p.provenance <;> simp [remoteDistance,CanonicalBranchNode.forcedLeaf,representedRule1bObservation,tag] <;> exact index
    obtain ⟨d,hd⟩ := hd
    obtain ⟨k,hk⟩ : ∃ k, m.canonicalRootKeyAuthoritativeWithRule1b? (remoteDistance depth) p true = some k := by
      simp [canonicalRootKeyAuthoritativeWithRule1b?,hl,hd]
    obtain ⟨ks,hks⟩ : ∃ ks, (children t).mapM (fun u => readSide m f (depth+1) (cut t u (some back)) u) = some ks :=
      CertifiedLocalizedCIPInput.mapM_total_of_forall_exists _ _ (fun u mem => ih (ok.2 u mem) _ _)
    exact ⟨_,Option.bind_eq_some_iff.mpr ⟨_,hks,Option.bind_eq_some_iff.mpr ⟨_,hk,rfl⟩⟩⟩

/-- Every directed side of every reachable occurrence in any core-copy
projection of a successful authoritative root has a constitutional key.
Duplicate distances use their stored chemical-root histories. -/
theorem projected_side_total {m : RawMolecule} (well : m.WellFormed) (labels : MancudeRule1aSupported m)
    {root t} (inside : root < m.atomCount) (read : comparisonRoot? m root = some t)
    (core policy : Nat → Nat → Bool) {c : Cursor}
    (route : Reach ⟨RingCoreCopies.project core policy t,none⟩ c)
    {s} (member : s ∈ c.sides) (depth : Nat) (back : CanonicalSourceTree) :
    ∃ k, readSide m (2*m.atomCount+3) depth back s = some k := by
  apply read_fits m labels _ depth back
  have h := projection_fits core policy (root_fits well inside read)
  exact sides_fit route h (b := m.atomCount+1) (by simp) (by omega) (by omega) _ member

/-- Exact remaining domain of the production donor reader on any such
projection. Once the site, walk and incidence checks pass, all four
component keys are constructed. -/
theorem donor_domain {m : RawMolecule} (well : m.WellFormed) (labels : MancudeRule1aSupported m)
    {root t} (inside : root < m.atomCount) (read : comparisonRoot? m root = some t)
    (core policy : Nat → Nat → Bool) (path : List Nat) :
    let view := RingCoreCopies.project core policy t
    let site := path.getLast?.getD root
    let ns := m.writtenNeighbors site
    (∃ rays, RingAlkeneAuxiliary.donorRays? m root path view = some rays) ↔
      (m.atomZAt site == 6 && ns.length == 4 && decide (RingSilentPair.Neighbors m site ns)) = true ∧
      ∃ c, RingTwoSidedDonors.follow? path ⟨view,none⟩ = some c ∧
        (c.sides.all (RingAlkeneAuxiliary.donorHead m root path) &&
          decide ((c.sides.map fun s => (source s).atom).Perm ns)) = true := by
  intro view site ns
  have incident := RingTwoSidedDonors.follow_incident path (⟨view,none⟩ : Cursor)
  cases step : RingTwoSidedDonors.follow? path ⟨view,none⟩ with
  | none =>
    rw [step] at incident
    simp [RingAlkeneAuxiliary.donorRays?,← incident,guard]
  | some c =>
    rw [step] at incident
    have keys : ∃ rs, c.sides.mapM (fun side => do
        let k ← readSide m (2*m.atomCount+3) 1 view side
        pure (⟨(source side).atom,k.constitutional⟩ : RingAlkeneAuxiliary.DonorRay)) = some rs := by
      apply CertifiedLocalizedCIPInput.mapM_total_of_forall_exists
      intro s mem
      obtain ⟨k,hk⟩ := projected_side_total well labels inside read core policy (follow_reach path step) mem 1 view
      exact ⟨_,Option.bind_eq_some_iff.mpr ⟨_,hk,rfl⟩⟩
    obtain ⟨rs,hr⟩ := keys
    dsimp only [ns,site]
    unfold RingAlkeneAuxiliary.donorRays?
    rw [show incidentAt? path none view = some c.sides from incident.symm]
    simp [guard]
    split_ifs <;> simp_all [readSide]

/-- All-length instantiation with existence of the actual sorted root. -/
theorem family_total (n : Nat) (once high : Bool) (root : Nat)
    (inside : root < (molecularGraph n once high).atomCount) :
    let m := molecularGraph n once high
    ∃ t, comparisonRoot? m root = some t ∧ ∀ core policy (c : Cursor),
      Reach ⟨RingCoreCopies.project core policy t,none⟩ c → ∀ s ∈ c.sides, ∀ depth back,
        ∃ k, readSide m (2*m.atomCount+3) depth back s = some k := by
  obtain ⟨t,ht⟩ := PartnerRootTotal.comparison_root _ _ _ _ inside
  exact ⟨t,ht,fun core policy _ route _ mem => projected_side_total
    (PartnerRootTotal.admitted n once high).1 (PartnerRootTotal.supported n once high)
    inside ht core policy route mem⟩

end PartnerComponentTotal
assert_kernel_only PartnerComponentTotal.projected_side_total
assert_kernel_only PartnerComponentTotal.family_total
assert_kernel_only PartnerComponentTotal.donor_domain

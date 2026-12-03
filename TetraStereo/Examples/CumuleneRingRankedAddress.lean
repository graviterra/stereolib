import TetraStereo.Examples.CumuleneRingEndParity
import TetraStereo.OneCenter.CanonicalRule3SortInvariance
import TetraStereo.OneCenter.CIPAuthoritativeSourceTreeAlignment

/-! The donor lies in the first ranked carbon child at every methylene on
either incoming arm. Its addressed occurrence therefore has all-zero slots. -/
namespace TetraStereo.Examples.CumuleneRingFamily.RawTrees
open OneCenter Engine RawMolecule
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private RingAlkeneAuxiliary.component? RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children RingAlkeneAuxiliary.cut
  RingAlkeneAuxiliary.comparisonRoot? RingAlkeneAuxiliary.armWithDonors? RingAlkeneAuxiliary.armWithEdge?
  RingAlkeneAuxiliary.tetraCandidate RingAlkeneAuxiliary.constitution? from TetraStereo.Engine.RingAlkeneAuxiliary
open private RingSourceTreeTransport.forest_related from TetraStereo.Engine.RingSourceTreeTransport
open private RawMolecule.pairwise_sortCanonicalRule3Keys RawMolecule.descendingKey from TetraStereo.OneCenter.CanonicalRule3SortInvariance
open private prefixNode nextNode donorNode children_prefix source_rows next_eq from TetraStereo.Examples.CumuleneRingDonorTrees
open private arm_generated complete_component from TetraStereo.Examples.CumuleneRingArmOccurrences
open private child atom_h arm_bounds from TetraStereo.Examples.CumuleneRingReturn
open private carbon_Z from TetraStereo.Examples.CumuleneRingPendant
open private firstH shared from TetraStereo.Examples.CumuleneRingRawTrees
open private start carbonCount TetraStereo.Examples.CumuleneRingFamily.donor from TetraStereo.Examples.CumuleneRingFamily
open private armData from TetraStereo.Examples.CumuleneRingEndParity
set_option autoImplicit false

private abbrev KeyRead (k d depth : Nat) (back t : CanonicalSourceTree) :=
  RingAlkeneAuxiliary.component? (molecule k) (fun _ => representedRule1bObservation)
    (fun _ _ _ => some none) d depth back t none

private theorem root_fields (k d depth : Nat) (back t : CanonicalSourceTree) (key : CanonicalRule3Key)
    (read : KeyRead k d depth back t = some key) :
    ([],RingAlkeneAuxiliary.source t) ∈ key.constitutional.sourceNodes.flatten ∧
    ∃ label tail, (molecule k).canonicalRule1aLabelAuthoritative? (RingAlkeneAuxiliary.source t) = some label ∧
      key.constitutional.rule1a = [([],label)] :: tail := by
  cases d with
  | zero => contradiction
  | succ d =>
    unfold KeyRead RingAlkeneAuxiliary.component? at read
    obtain ⟨ks,_,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rk,hr,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    unfold canonicalRootKeyAuthoritativeWithRule1b? at hr
    obtain ⟨z,hz,rest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    exact ⟨.head _,z,_,hz,rfl⟩

private theorem hydrogen_less {h c : CanonicalRule3Key} {ts us : RingAlkeneLocality.Layers}
    (hh : h.constitutional.rule1a = [([],⟨1,1⟩)]::ts) (cc : c.constitutional.rule1a = [([],⟨6,1⟩)]::us) :
    compareCanonicalRule3Keys h c = .lt := by
  simp only [compareCanonicalRule3Keys,Ordering.byKey,canonicalRule3Observable,compareCanonicalRule3Observable,
    compareConstitutionalObservable,compareLex,hh,cc,mapCanonicalAtomicLayers,List.map_cons,
    compareSparseCanonicalLayers,List.compareLex_cons_cons]
  have first : compareSparseCanonicalLayer compareRule1aValue
      (mapCanonicalAtomicLayer [([],⟨1,1⟩)]) (mapCanonicalAtomicLayer [([],⟨6,1⟩)]) = .lt := by decide +kernel
  rw [first]
  rfl

private theorem map_pairs {α β : Type} (f : α → Option β) (xs : List α) (ks : List β) (ok : xs.mapM f = some ks) :
    (∀ x ∈ xs, ∃ q ∈ ks, f x = some q) ∧ (∀ q ∈ ks, ∃ x ∈ xs, f x = some q) := by
  induction xs generalizing ks with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨q,hq,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨qs,hqs,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    obtain ⟨a,b⟩ := ih qs hqs
    simp only [List.mem_cons]
    constructor
    · rintro y (rfl|hy)
      · exact ⟨q,Or.inl rfl,hq⟩
      · exact (a y hy).imp (fun z h => ⟨Or.inr h.1,h.2⟩)
    · rintro z (rfl|hz)
      · exact ⟨x,Or.inl rfl,hq⟩
      · exact (b z hz).imp (fun y h => ⟨Or.inr h.1,h.2⟩)
private theorem first_child (k d depth : Nat) (back t a h₀ h₁ : CanonicalSourceTree)
    (kids : RingSourceTreeTransport.RelatedList [a,h₀,h₁] (RingAlkeneAuxiliary.children t))
    (label : ∀ v ∈ [a,h₀,h₁], (molecule k).canonicalRule1aLabelAuthoritative? (RingAlkeneAuxiliary.source v) =
      some (⟨if v=a then 6 else 1,1⟩ : CIPAtomicLabel))
    (ks : List CanonicalRule3Key)
    (ok : (RingAlkeneAuxiliary.children t).mapM (fun u => KeyRead k d (depth+1) (RingAlkeneAuxiliary.cut t u (some back)) u) = some ks) :
    ∃ u key others, RingSourceTreeTransport.Related a u ∧ KeyRead k d (depth+1) (RingAlkeneAuxiliary.cut t u (some back)) u = some key ∧
      sortCanonicalRule3Keys ks = key :: others := by
  let canon := RingSourceTreeTransport.canonical
  have mem (v : CanonicalSourceTree) (hv : v ∈ [a,h₀,h₁]) : ∃ u ∈ RingAlkeneAuxiliary.children t, canon v = canon u := by
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp (kids.mem_iff.mp (List.mem_map_of_mem (f := canon) hv))
    exact ⟨u,hu,eq.symm⟩
  obtain ⟨c,hc,relc⟩ := mem a (.head _)
  obtain ⟨ck,hck,readC⟩ := (map_pairs _ _ _ ok).1 c hc
  have fields := (root_fields _ _ _ _ _ _ readC).2
  obtain ⟨z,tail,zread,charge⟩ := fields
  have za := label a (.head _)
  have source : RingAlkeneAuxiliary.source a = RingAlkeneAuxiliary.source c := (RingSourceTreeTransport.forest_related (t := a) (u := c) relc).1
  rw [source,zread] at za
  have zeq : z = ⟨6,1⟩ := Option.some.inj (by simpa using za)
  subst z
  have perm := sortCanonicalRule3Keys_perm ks
  have high := perm.mem_iff.mpr hck
  generalize sorted : sortCanonicalRule3Keys ks = ranked
  cases ranked with
  | nil => simp [sorted] at high
  | cons key rest =>
    rw [sorted] at perm high
    obtain ⟨u,hu,read⟩ := (map_pairs _ _ _ ok).2 key (perm.mem_iff.mp (.head _))
    obtain ⟨v,hv,rel⟩ := List.mem_map.mp (kids.mem_iff.mpr (List.mem_map_of_mem (f := canon) hu))
    by_cases eq : v = a
    · subst v; exact ⟨u,key,rest,rel,read,rfl⟩
    have hvz := label v hv
    rw [if_neg eq,(RingSourceTreeTransport.forest_related (t := v) (u := u) rel).1] at hvz
    obtain ⟨label,ts,rr,hh⟩ := (root_fields _ _ _ _ _ _ read).2
    rw [hvz] at rr
    obtain rfl := Option.some.inj rr
    have low := hydrogen_less hh charge
    have ordered := RawMolecule.pairwise_sortCanonicalRule3Keys ks
    rw [sorted] at ordered
    cases high with
    | head =>
      have eq := (List.cons.inj (hh.symm.trans charge)).1
      contradiction
    | tail _ hm => exact False.elim ((List.pairwise_cons.mp ordered).1 _ hm low)

private theorem child_label (k : Nat) (p : CanonicalBranchNode) (v : Nat) :
    (molecule k).canonicalRule1aLabelAuthoritative? (child p v) = some ⟨(molecule k).atomZAt v,1⟩ := by
  unfold child
  split <;> rfl

private theorem corridor_entry (k i j n rawFuel d depth : Nat) (arm : i<2) (len : j+n=k+2)
    (t back : CanonicalSourceTree) (key : CanonicalRule3Key)
    (rel : RingSourceTreeTransport.Related (unfoldRows k (rawFuel+n+1) (prefixNode k i j)) t)
    (read : KeyRead k d depth back t = some key) :
    (List.replicate (n+1) 0,donorNode k i) ∈ key.constitutional.sourceNodes.flatten := by
  cases d with
  | zero => contradiction
  | succ d =>
    let p := prefixNode k i j
    let f := rawFuel+n
    let a := unfoldRows k f (nextNode k i j)
    let h := fun e => unfoldRows k f (child p (firstH k p.atom+e))
    have kids := (RingSourceTreeTransport.forest_related rel).2
    rw [unfoldRows,children_prefix _ _ _ arm (by omega)] at kids
    change RingSourceTreeTransport.RelatedList [a,h 0,h 1] (RingAlkeneAuxiliary.children t) at kids
    have cZ : (molecule k).atomZAt (nextNode k i j).atom = 6 := by
      apply carbon_Z
      have idx : j ≤ k+2 := by omega
      have bound := (arm_bounds k i j arm idx).2
      unfold nextNode
      split <;> simp [prefixNode,donorNode,shared,TetraStereo.Examples.CumuleneRingFamily.donor,carbonCount,start] at * <;> omega
    let label := fun v => (molecule k).canonicalRule1aLabelAuthoritative? (RingAlkeneAuxiliary.source v)
    have carbon : label a = some ⟨6,1⟩ := by
      simp only [label,a,source_rows]
      rw [← cZ,← next_eq,child_label]; rfl
    have hz (e : Nat) (he : e<2) : label (h e) = some ⟨1,1⟩ := by
      obtain ⟨low,high⟩ := arm_bounds k i j arm (by omega)
      simp only [label,h,source_rows,child_label]
      rw [atom_h k p.atom e low high he]
    have labels (v : CanonicalSourceTree) (mem : v ∈ [a,h 0,h 1]) :
        label v = some ⟨if v=a then 6 else 1,1⟩ := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · simpa using carbon
      · have one := hz 0 (by decide)
        split
        · rename_i eq; rw [eq,carbon] at one; contradiction
        · exact one
      · have one := hz 1 (by decide)
        split
        · rename_i eq; rw [eq,carbon] at one; contradiction
        · exact one
    unfold KeyRead RingAlkeneAuxiliary.component? at read
    obtain ⟨ks,hks,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rk,_,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    obtain ⟨u,q,others,same,readU,sorted⟩ := first_child k d depth back t a (h 0) (h 1) kids labels ks hks
    have mark : (List.replicate n 0,donorNode k i) ∈ q.constitutional.sourceNodes.flatten := by
      cases n with
      | zero =>
        have eq : j=k+2 := by omega
        have node := (RingSourceTreeTransport.forest_related same).1
        simp only [a,source_rows,nextNode,if_pos eq] at node
        rw [node]
        exact (root_fields _ _ _ _ _ _ readU).1
      | succ n =>
        have no : j ≠ k+2 := by omega
        have sub : RingSourceTreeTransport.Related (unfoldRows k (rawFuel+n+1) (prefixNode k i (j+1))) u := by
          simpa only [a,f,nextNode,if_neg no] using same
        exact corridor_entry k i (j+1) n rawFuel d _ arm (by omega) u _ q sub readU
    simp only [assembleCanonicalRule3Key,assembleCanonicalBranchKey,sorted,List.flatten_append,List.mem_append]
    right
    apply (mem_mergeCanonicalSourceChildren_flatten_iff _ _).mpr
    exact ⟨(q.constitutional,0),.head _,_,mark,by simp [List.replicate_succ]⟩
termination_by n

/-- Every incoming methylene puts its carbon continuation in sibling slot
zero. Both arm tables therefore locate their unique donor at the very same
ranked address, of length k+3. -/
theorem ranked_donor_address (k i : Nat) (arm : i<2) :
    ringArmAddress? k i = some (List.replicate (k+3) 0) := by
  obtain ⟨root,t,hr,sel,rel,_⟩ := arm_occurrence k i arm
  let d := (molecule k).atomCount+1
  let rawFuel := d-(k+3)
  have bound : d=rawFuel+(k+2)+1 := by dsimp [rawFuel,d]; rw [atom_count]; omega
  obtain ⟨key,read⟩ := complete_component k _ _ (arm_generated k i arm) t (RingAlkeneAuxiliary.cut root t none) 1 rel
  change RingSourceTreeTransport.Related (unfoldRows k d (prefixNode k i 0)) t at rel
  rw [bound] at rel
  have entry := corridor_entry k i 0 (k+2) rawFuel _ _ arm (by omega) t _ key rel read
  obtain ⟨r,ls,addr,hr',data⟩ := arm_donor_singleton k i arm
  rw [hr] at hr'
  obtain rfl := Option.some.inj hr'
  have present : (List.replicate (k+3) 0,donorNode k i) ∈ key.constitutional.sourceNodes.flatten.filter
      (fun e => RingAlkeneAuxiliary.tetraCandidate (molecule k) e.2) :=
    List.mem_filter.mpr ⟨entry,(unique_donor _ _).2 ⟨rfl,rfl⟩⟩
  have extracted := data
  simp only [RingAlkeneAuxiliary.armWithDonors?,RingAlkeneAuxiliary.armWithEdge?,sel,read,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at extracted
  rw [extracted.2] at present
  have eq : List.replicate (k+3) 0 = addr := (Prod.mk.inj (List.mem_singleton.mp present)).1
  simp [ringArmAddress?,armData,hr,data,eq]

theorem agreement_iff_constitution (k : Nat) : ringArmAgreement? k = some () ↔
    RingAlkeneAuxiliary.constitution? (molecule k) 0 (start k 0) (start k 1) = some .eq := by
  rw [ring_arm_agreement_iff,ranked_donor_address k 0 (by decide),ranked_donor_address k 1 (by decide)]
  simp


/-- The public reading now needs only the primary constitutional tie of
the two unprojected ring ligands, once per molecule. -/
theorem public_of_ring_tie (k : Nat)
    (tie : RingAlkeneAuxiliary.constitution? (molecule k) 0 (start k 0) (start k 1) = some .eq)
    (s : RingCoreCopies.Edges) (sub : s.Sublist (interior k)) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) (geometry k (molecule k)) 0 (far k) s =
      some (expected k (s == interior k)) :=
  public_of_arm_agreement k ((agreement_iff_constitution k).2 tie) s sub


end TetraStereo.Examples.CumuleneRingFamily.RawTrees

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.ranked_donor_address
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.agreement_iff_constitution

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.RawTrees.public_of_ring_tie

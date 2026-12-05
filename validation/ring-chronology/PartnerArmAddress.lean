import PartnerCopyCorridor
import TetraStereo.Examples.CumuleneRingRankedAddress

/-! Locate a carbon reached through any resolved methylene corridor in the
sorted source table used by the alkene end compiler. -/
namespace PartnerArmAddress
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule PartnerCopyCorridor
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private component? source children cut from TetraStereo.Engine.RingAlkeneAuxiliary
open private Label from PartnerCopyCorridor
open private hydrogen_less map_pairs from TetraStereo.Examples.CumuleneRingRankedAddress
open private pairwise_sortCanonicalRule3Keys from TetraStereo.OneCenter.CanonicalRule3SortInvariance

abbrev Read (m : RawMolecule) := component? m (fun _ => representedRule1bObservation) (fun _ _ _ => some none)

private theorem root_data {m : RawMolecule} {d depth back t k} (read : Read m d depth back t none = some k) :
    ([],source t) ∈ k.constitutional.sourceNodes.flatten ∧
    ∃ z tail, m.canonicalRule1aLabelAuthoritative? (source t) = some z ∧
      k.constitutional.rule1a = [([],z)] :: tail := by
  cases d with
  | zero => contradiction
  | succ d =>
    unfold Read component? at read
    obtain ⟨ks,_,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rk,hr,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    unfold canonicalRootKeyAuthoritativeWithRule1b? at hr
    obtain ⟨z,hz,rest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    exact ⟨.head _,z,_,hz,rfl⟩

private theorem head_row {m : RawMolecule} {d depth back t k z} (read : Read m d depth back t none = some k)
    (lab : Label m t z) : ∃ tail, k.constitutional.rule1a = [([],⟨z,1⟩)] :: tail := by
  obtain ⟨_,tail,eq,row⟩ := (root_data read).2
  rw [lab] at eq; cases eq; exact ⟨tail,row⟩

private theorem carbon_first {m : RawMolecule} {t a h j d depth back ks}
    (perm : (children t).Perm [a,h,j]) (carbon : Label m a 6) (lh : Label m h 1) (lj : Label m j 1)
    (read : (children t).mapM (fun u => Read m d depth (cut t u (some back)) u none) = some ks) :
    ∃ key rest, Read m d depth (cut t a (some back)) a none = some key ∧ sortCanonicalRule3Keys ks = key :: rest := by
  obtain ⟨ck,ckMem,ckRead⟩ := (map_pairs _ _ _ read).1 a (perm.mem_iff.mpr (.head _))
  obtain ⟨_,cRow⟩ := head_row ckRead carbon
  have contains := (sortCanonicalRule3Keys_perm ks).mem_iff.mpr ckMem
  have ordered := pairwise_sortCanonicalRule3Keys ks
  cases sorted : sortCanonicalRule3Keys ks with
  | nil => simp [sorted] at contains
  | cons k rest =>
    rw [sorted] at contains ordered
    have kMem := (sortCanonicalRule3Keys_perm ks).mem_iff.mp (sorted ▸ List.mem_cons_self : k ∈ sortCanonicalRule3Keys ks)
    obtain ⟨u,um,ur⟩ := (map_pairs _ _ _ read).2 k kMem
    by_cases eq : u = a
    · exact ⟨k,rest,eq ▸ ur,rfl⟩
    have low : Label m u 1 := by
      rcases List.mem_cons.mp (perm.mem_iff.mp um) with same|other
      · contradiction
      · rcases List.mem_cons.mp other with rfl|last
        · exact lh
        · exact (List.mem_singleton.mp last) ▸ lj
    obtain ⟨_,hRow⟩ := head_row ur low
    have lt := hydrogen_less hRow cRow
    rcases List.mem_cons.mp contains with same|there
    · subst ck
      have bad := (List.cons.inj (hRow.symm.trans cRow)).1
      contradiction
    · exact False.elim ((List.pairwise_cons.mp ordered).1 ck there lt)

/-- Each spacer contributes one zero to the ranked address. The endpoint
may itself have an arbitrarily branched continuation. -/
theorem corridor_address {m : RawMolecule} {len t tip fuel depth back key}
    (chain : Corridor m len t tip) (tipC : Label m tip 6) (read : Read m fuel depth back t none = some key) :
    (List.replicate len 0,source tip) ∈ key.constitutional.sourceNodes.flatten := by
  induction chain generalizing fuel depth back key with
  | atFork => exact (root_data read).1
  | @spacer len t a h j tip _ layout chain lh _ lj _ ih =>
    have carbon : Label m a 6 := by cases chain with | atFork => exact tipC | spacer z => exact z
    cases fuel with
    | zero => contradiction
    | succ d =>
      unfold Read component? at read
      obtain ⟨ks,hks,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨rk,_,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      obtain ⟨q,qs,readU,sorted⟩ := carbon_first layout carbon lh lj hks
      have mark := ih tipC readU
      simp only [assembleCanonicalRule3Key,assembleCanonicalBranchKey,sorted,List.flatten_append,List.mem_append]
      right
      apply (mem_mergeCanonicalSourceChildren_flatten_iff _ _).mpr
      exact ⟨(q.constitutional,0),.head _,_,mark,by simp [List.replicate_succ]⟩

end PartnerArmAddress
assert_kernel_only PartnerArmAddress.corridor_address

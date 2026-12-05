import PartnerDicationAdmission
import PartnerDescriptorHorizon

/-! Exact observation depth for the public dication reader with access to both
copy policies, both donor approaches, the ring size and an arbitrary coordinate packet. -/
namespace PartnerPublicHorizon
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand RingAlkeneAuxiliary
open PartnerRingTopology PartnerDonorBranches PartnerPhysicalDonorKeys PartnerClosingRay PartnerCoordinateWitness
open PartnerDescriptorHorizon
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private donorPath from PartnerHalogenSpheres
open private perm_of_cover from PartnerMolecularForkDecision
open private reference same_prefix labelled observe truncate restrict from PartnerDescriptorHorizon
open private geom from PartnerDepth

/-- All four addressed donor-ray prefixes on both approaches, observed separately
under the retained and counted-once treatments of the target bond. -/
def BothViews (n : Nat) (high : Bool) (d : Nat) (rows : Bool → Bool → Rows) : Prop :=
  let m := molecularGraph n true high
  ∃ root, comparisonRoot? m 0 = some root ∧ ∀ policy right, ∃ rays,
    donorRays? m 0 (donorPath n right) (projected policy root) = some rays ∧
      (rays.map (observe d)).Perm (rows policy right)

private def common (n d : Nat) (policy right : Bool) : Rows :=
  labelled n right ((reference n policy).take d) ((reference n true).take d)
    ((closing n).take d) (([[([],1)]] : Table).take d)

/-- Switching the halogen placement remains invisible in both policy runs up to
the same depth, although the two policy runs can already differ from each other. -/
theorem simultaneous_prefix (n : Nat) (high : Bool) {d : Nat} (short : d ≤ 2*n+7) :
    BothViews n high d (common n d) := by
  obtain ⟨root,built⟩ := PartnerRootTotal.comparison_root n true high 0
    (by rw [PartnerHydrogenInventory.expanded_size]; omega)
  refine ⟨root,built,?_⟩
  intro policy right
  obtain ⟨t,rs,ht,got,four,a,am,b,bm,aid,bid,x,y,ka,kb⟩ := physical_pair n true high policy right
  rw [built] at ht; cases ht
  obtain ⟨c,cm,h,hm,cid,hid,kc,kh⟩ := other_two n true high policy right built got
  have nd : ([a,b,c,h].map DonorRay.atom).Nodup := by
    cases right <;> simp [aid,bid,cid,hid,incoming,start,tether] <;> omega
  have perm : rs.Perm [a,b,c,h] :=
    perm_of_cover (nd.of_map _) (by simpa using And.intro am (And.intro bm (And.intro cm hm))) four
  have shorten {u v : Table} (eq : u.take (2*n+7) = v.take (2*n+7)) : u.take d = v.take d := by
    simpa only [List.take_take,Nat.min_eq_left short] using congrArg (List.take d) eq
  have left := shorten (same_prefix n policy high x []).1
  have tetherKey := shorten (same_prefix n true high [] y).2
  refine ⟨rs,got,(perm.map (observe d)).trans (List.Perm.of_eq ?_)⟩
  simp [common,labelled,observe,aid,bid,cid,hid,ka,kb,kc,kh,left,tetherKey]

/-- Use the counted-once prefix on the first approach to identify the placement.
The remaining calculation reads the supplied geometry at explicit atom indices. -/
def predictFromRows (n : Nat) (g : SpatialConfiguration) (rows : Rows) : Option StereoOutcome :=
  if classify n (rows.map (truncate (2*n+8))) == some (.enantiomorphicDoubleBond .seqTrans)
    then PartnerDicationAdmission.brRead n g else none

/-- Exact cutoff for predicting the public result on every coordinate packet.
The predictor knows the ring size and may inspect both π-copy treatments. -/
theorem exact_public_threshold (n d : Nat) :
    (∃ predict : SpatialConfiguration → (Bool → Bool → Rows) → Option StereoOutcome,
      ∀ high rows, BothViews n high d rows → ∀ g,
        predict g rows = RingMonoalkeneCopyAudit.stereoFromRaw? (molecularGraph n true high) g 0 1)
      ↔ 2*n+8 ≤ d := by
  constructor
  · rintro ⟨predict,correct⟩
    by_contra small
    have short : d ≤ 2*n+7 := by omega
    let g := geom (molecularGraph n true true) n
    have f := correct false _ (simultaneous_prefix n false short) g
    have br := correct true _ (simultaneous_prefix n true short) g
    rw [PartnerPolicyCertificate.dication_fluorine] at f
    rw [PartnerDicationAdmission.public_descriptor n true] at br
    rw [f] at br
    contradiction
  · intro enough
    refine ⟨fun g rows => predictFromRows n g (rows true false),?_⟩
    intro high rows obs g
    obtain ⟨root,built,seen⟩ := obs
    have matchView : Visible n true high d (rows true) := ⟨root,built,seen true⟩
    have detected := sufficient n true high (restrict matchView enough)
    rw [descriptor] at detected
    rw [PartnerDicationAdmission.public_geometry]
    cases high <;> simp [predictFromRows,detected,PartnerFourRayOrder.incomingWins]

end PartnerPublicHorizon
assert_kernel_only PartnerPublicHorizon.simultaneous_prefix
assert_kernel_only PartnerPublicHorizon.exact_public_threshold

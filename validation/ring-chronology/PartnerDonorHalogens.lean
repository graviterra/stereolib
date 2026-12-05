import PartnerHalogenEntries

/-! The physical halogen witnesses occur in the four-ray production return. -/
namespace PartnerDonorHalogens
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid
open PartnerRingTopology PartnerDonorBranches PartnerTetherForks PartnerHalogenSpheres RingAlkeneAuxiliary
open private source children comparisonRoot? incidentAt? from TetraStereo.Engine.RingAlkeneAuxiliary
open private input_read from TetraStereo.Engine.RingRawForkExchange
open private readSide from PartnerComponentTotal
open private donorPath from PartnerHalogenSpheres
open private bound from PartnerRingTopology
open private core_carbon from PartnerForkLabels
open private realStep from TetraStereo.Engine.RingEndocyclicCoreCut
open private singles singles_iff threshold from PartnerDonorBranches

private theorem neighbors (n : Nat) (once high right : Bool) :
    let m := molecularGraph n once high
    (m.writtenNeighbors 2).Perm (donorSites n right) ∧ RingSilentPair.Neighbors m 2 (m.writtenNeighbors 2) := by
  intro m
  have size : m.atomCount = 24*n+85 := PartnerHydrogenInventory.expanded_size ..
  have ex := WrittenNeighborExact.at m (withExplicitHydrogens_writtenNeighborExact _) ⟨2,by omega⟩
  let sites := donorSites n right
  have inventory := donor_inventory n once high right
  have nd : sites.Nodup := by cases right <;> simp [sites,donorSites,incoming,start,tether] <;> omega
  have inBounds (a : Nat) (ha : a ∈ sites) : a < m.atomCount := by
    cases right <;> simp [sites,donorSites,incoming,start,tether] at ha <;> omega
  have orders (a : Nat) : m.bondOrder 2 a = if a ∈ sites then 1 else 0 := by
    by_cases self : 2 = a
    · subst a
      have outside : 2 ∉ sites := by cases right <;> simp [sites,donorSites,incoming,start,tether] <;> omega
      simp [bondOrder,outside]
    by_cases yes : a ∈ sites
    · rw [if_pos yes]
      exact local_order m 2 a 1 self (inventory.mem_iff.mpr ((singles_iff _ _ _).mpr ⟨yes,rfl⟩))
        (fun w h => ((singles_iff _ _ _).mp (inventory.mem_iff.mp h)).2)
    · rw [if_neg yes]
      apply Nat.eq_zero_of_not_pos
      rintro pos
      obtain ⟨k,h,_⟩ := (threshold m 2 a 0 self).mp pos
      exact yes ((singles_iff _ _ _).mp (inventory.mem_iff.mp h)).1
  have perm : (m.writtenNeighbors 2).Perm sites := by
    apply (List.perm_ext_iff_of_nodup ex.1 nd).mpr
    intro a
    constructor
    · intro ha
      have pos := (ex.2.2 ⟨a,ex.2.1 _ ha⟩).mp ha
      change 0 < m.bondOrder 2 a at pos
      by_contra no
      simp [orders,no] at pos
    · intro ha
      exact (ex.2.2 ⟨a,inBounds a ha⟩).mpr (by change 0 < m.bondOrder 2 a; simp [orders,ha])
  exact ⟨perm,ex.1,ex.2.1,fun b => by simpa only [perm.mem_iff] using orders b.val⟩

theorem donor_read (n : Nat) (once high right : Bool) {t}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t) (core policy) :
    ∃ rays, donorRays? (molecularGraph n once high) 0 (donorPath n right)
      (RingCoreCopies.project core policy t) = some rays := by
  let m := molecularGraph n once high
  let path := donorPath n right
  let d : CanonicalBranchNode := ⟨2,incoming n right,2 :: (arm n right).reverse ++ [0],.realAtom⟩
  let ends := [incoming n (!right),tether n,8*n+35]
  have physical := donor_children n once high right
  obtain ⟨c,run,eq,v,parent⟩ := PartnerProjectedPaths.projected_walk (PartnerRootTotal.admitted ..)
    (bound n once high) built core policy _ physical.1
  obtain ⟨back,prev,pid,real⟩ := parent (by simp)
  obtain ⟨⟨ret,keep,perm⟩,_⟩ := PartnerProjectedPaths.view_layout v
  rw [eq] at perm
  have filtered : ((ends.map (realStep d)).filter ret) = ends.map (realStep d) :=
    List.filter_eq_self.mpr (fun q h => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact keep _ rfl)
  have kids : ((children c.tree).map source).Perm (ends.map (realStep d)) := (perm.trans (physical.2.filter _)) |>
    (fun h => filtered ▸ h)
  have inc : (c.sides.map fun s => (source s).atom).Perm (donorSites n right) := by
    have heads := kids.map (·.atom)
    simpa [Cursor.sides,prev,donorSites,ends,List.map_map,Function.comp_def,realStep,pid] using
      heads.cons (incoming n right)
  have every (s : CanonicalSourceTree) (hs : s ∈ c.sides) : (source s).provenance = .realAtom := by
    rcases List.mem_append.mp hs with prior|out
    · have same : s = back := by simpa [prev] using prior
      exact same ▸ real
    · obtain ⟨a,_,e⟩ := List.mem_map.mp (kids.mem_iff.mp (List.mem_map.mpr ⟨_,out,rfl⟩))
      rw [← e]; rfl
  have ok := neighbors n once high right
  apply (PartnerComponentTotal.donor_domain (PartnerRootTotal.admitted n once high).1 (PartnerRootTotal.supported n once high)
    (bound ..) built core policy path).mpr
  have site : path.getLast?.getD 0 = 2 := by simp [path,donorPath]
  rw [site]
  have len : ((molecularGraph n once high).writtenNeighbors 2).length = 4 := ok.1.length_eq
  refine ⟨by simp [core_carbon n once high 2 (by decide),len,ok.2],c,run,?_⟩
  apply Bool.and_eq_true_iff.mpr
  exact ⟨List.all_eq_true.mpr (fun s hs => by simp [donorHead,every s hs]),decide_eq_true (inc.trans ok.1.symm)⟩

private theorem returned_side {m root path view rays c}
    (walk : RingTwoSidedDonors.follow? path ⟨view,none⟩ = some c)
    (got : donorRays? m root path view = some rays) {s} (member : s ∈ c.sides) {k}
    (read : readSide m (2*m.atomCount+3) 1 view s = some k) :
    (⟨(source s).atom,k.constitutional⟩ : DonorRay) ∈ rays := by
  have sides := RingTwoSidedDonors.follow_incident path (⟨view,none⟩ : Cursor)
  rw [walk] at sides
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨ss,hs,rest⟩ := Option.bind_eq_some_iff.mp rest
  have eq : ss = c.sides := Option.some.inj (hs.symm.trans sides.symm)
  subst ss
  obtain ⟨_,_,all⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ray,hr,defn⟩ := input_read all member
  obtain ⟨key,hk,r⟩ := Option.bind_eq_some_iff.mp defn
  rw [show key = k from Option.some.inj (hk.symm.trans read)] at r
  cases r
  exact hr

private theorem four_rays {m root path view rays} (got : donorRays? m root path view = some rays) :
    rays.length = 4 := by
  obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨ss,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,second,rows⟩ := Option.bind_eq_some_iff.mp rest
  have extract {p : Prop} [Decidable p] {x : Unit} (g : (guard p : Option Unit) = some x) : p := by
    by_contra no
    simp [guard,no] at g
  have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (extract first)).1).2
  have b := of_decide_eq_true (Bool.and_eq_true_iff.mp (extract second)).2
  have count := (CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ rows).length_eq
  have equal := b.length_eq
  simp only [List.length_map] at equal
  exact count.symm.trans (equal.trans (eq_of_beq a))

/-- All four donor rays are returned and both real marker atoms have the
stated labels at the same sphere in their respective returned keys. -/
theorem returned_halogen_entries (n : Nat) (once high right : Bool) (core policy : Nat → Nat → Bool) :
    let m := molecularGraph n once high
    let d := 2*n+7
    ∃ t rays, comparisonRoot? m 0 = some t ∧
      donorRays? m 0 (donorPath n right) (RingCoreCopies.project core policy t) = some rays ∧ rays.length = 4 ∧
      ∃ a ∈ rays, ∃ b ∈ rays, a.atom = incoming n right ∧ b.atom = tether n ∧
        ∃ (pa pb : List Nat) (x y : CanonicalBranchNode), pa.length = d ∧ pb.length = d ∧
          x.provenance = .realAtom ∧ y.provenance = .realAtom ∧
          x.atom = alkeneArm n+(n+1) ∧ y.atom = haloArm n+(n+1) ∧
          (pa,x) ∈ a.key.sourceNodes.getD d [] ∧ (pb,y) ∈ b.key.sourceNodes.getD d [] ∧
          (pa,⟨if high then 35 else 9,1⟩) ∈ a.key.rule1a.getD d [] ∧ (pb,⟨17,1⟩) ∈ b.key.rule1a.getD d [] := by
  obtain ⟨t,built,c,back,out,ka,kb,x,y,pa,pb,walk,prev,pid,mem,oid,ra,rb,tail⟩ :=
    PartnerHalogenEntries.paired_entries n once high right core policy
  obtain ⟨rays,got⟩ := donor_read n once high right built core policy
  have ma := returned_side walk got (s := back) (by simp [Cursor.sides,prev]) ra
  have mb := returned_side walk got (s := out) (List.mem_append_right _ mem) rb
  exact ⟨t,rays,built,got,four_rays got,_,ma,_,mb,pid,oid,pa,pb,x,y,tail⟩

end PartnerDonorHalogens
assert_kernel_only PartnerDonorHalogens.donor_read
assert_kernel_only PartnerDonorHalogens.returned_halogen_entries

import PartnerPhysicalDonorKeys

/-! Exact first unequal sphere in the Rule 1a comparison at the shared donor. -/
namespace PartnerExactDonorDecision
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingRationalLigand RingAlkeneAuxiliary
open PartnerRingTopology PartnerDonorBranches PartnerCorridorOrders PartnerSortedContexts PartnerNearForkKeys
open PartnerPhysicalDonorKeys PartnerMolecularForkDecision PartnerLocalPrefix
open private stack from TetraStereo.Engine.RingRationalLigand
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private donorPath from PartnerHalogenSpheres

/-- The fork's spare branches can have arbitrary different continuations.
Their identical physical methylene prefixes cover the partner decision. -/
theorem matched_rows (n : Nat) (once high : Bool) (x y : Table) :
    let a := donorRows n high false once x
    let b := donorRows n high true once y
    if high then FirstGreater 35 (2*n+7) a b else FirstGreater 17 (2*n+7) b a := by
  have lift {z a b} (win : FirstGreater z (n+2) a b) (x y : Table) :
      FirstGreater z (2*n+7)
        (extend (n+4) (stack 6 (a :: extend (n+3) x :: copies once)))
        (extend (n+4) (stack 6 (b :: extend (n+3) y :: copies once))) := by
    have same := common_prefix (n+3) x y
    have siblings : ((extend (n+3) x :: copies once).map (List.take (n+3))).Perm
        ((extend (n+3) y :: copies once).map (List.take (n+3))) := by
      simp only [List.map_cons,same]; exact List.Perm.refl _
    exact (show (n+2+1)+(n+4) = 2*n+7 by omega) ▸ transfer (win.parent 6 siblings) (n+4)
  have rank := PartnerMatchedFork.halogen_placements n (copies once)
  cases high
  · exact lift rank.2 y x
  · exact lift rank.1 x y

def OrderedAt (m : RawMolecule) (a b : DonorRay) (earlier : Nat) (wins : Bool) : Prop :=
  let x := mapCanonicalAtomicLayers a.key.rule1a
  let y := mapCanonicalAtomicLayers b.key.rule1a
  let sign := if wins then Ordering.gt else .lt
  x.take earlier = y.take earlier ∧ compareTable (x.take (earlier+1)) (y.take (earlier+1)) = sign ∧
    compareSparseCanonicalLayers compareCIPAtomicLabel a.key.rule1a b.key.rule1a = sign ∧ donorRayBefore m a b = wins

private theorem signed {m a b n high}
    (cmp : if high then FirstGreater 35 n (mapCanonicalAtomicLayers a.key.rule1a) (mapCanonicalAtomicLayers b.key.rule1a)
      else FirstGreater 17 n (mapCanonicalAtomicLayers b.key.rule1a) (mapCanonicalAtomicLayers a.key.rule1a)) :
    OrderedAt m a b n high := by
  cases high
  · change FirstGreater _ _ _ _ at cmp
    have full := PartnerForkOrders.reverse_order cmp.full
    rw [compare_projection] at full
    exact ⟨cmp.earlier.symm,PartnerForkOrders.reverse_order cmp.ordered,full,by simp [donorRayBefore,full]⟩
  · change FirstGreater _ _ _ _ at cmp
    have full := cmp.full
    rw [compare_projection] at full
    exact ⟨cmp.earlier,cmp.ordered,full,by simp [donorRayBefore,full]⟩

/-- The complete production donor rays first separate at 2n+8 under matched
copy treatment, and at n+6 under mismatched treatment. This covers either
orientation and both neutral and charged scaffolds, including n=0. -/
theorem all_policies (n : Nat) (once high s right : Bool) :
    let m := molecularGraph n once high
    ∃ t rays, comparisonRoot? m 0 = some t ∧ donorRays? m 0 (donorPath n right) (projected s t) = some rays ∧
      rays.length = 4 ∧ ∃ a ∈ rays, ∃ b ∈ rays, a.atom = incoming n right ∧ b.atom = tether n ∧
        OrderedAt m a b (if s == once then 2*n+7 else n+5) (if s == once then high else once) := by
  intro m
  by_cases matchCopy : s = once
  · subst s
    obtain ⟨t,rays,built,got,four,a,ma,b,mb,aid,bid,x,y,ka,kb⟩ := physical_pair n once high once right
    refine ⟨t,rays,built,got,four,a,ma,b,mb,aid,bid,?_⟩
    simp only [beq_self_eq_true,if_true]
    apply signed
    rw [ka,kb]
    exact matched_rows n once high x y
  · obtain ⟨t,rays,built,got,four,a,ma,b,mb,aid,bid,same,_,decides⟩ :=
      PartnerSignedCopyDecision.copy_decision n once high s right
    refine ⟨t,rays,built,got,four,a,ma,b,mb,aid,bid,?_⟩
    simp only [beq_eq_false_iff_ne.mpr matchCopy,Bool.false_eq_true,if_false]
    exact ⟨same,decides matchCopy⟩
end PartnerExactDonorDecision
assert_kernel_only PartnerExactDonorDecision.matched_rows
assert_kernel_only PartnerExactDonorDecision.all_policies

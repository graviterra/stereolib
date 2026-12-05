import PartnerNoFixedHorizon
import PartnerCorridorOrders

/-! The unselected ring arm and the side chain at the tether fork both
start with enough real methylenes to hide their different continuations. -/
namespace PartnerSpareArms
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingRationalLigand
open PartnerRingTopology PartnerDepth.Molecules PartnerTetherForks PartnerDonorBranches PartnerMethyleneWalk
open PartnerProjectedPaths PartnerPhysicalFork PartnerCorridorOrders PartnerLocalPrefix RawRingClosure
open private source children comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private path_chain bound arm_edges from PartnerRingTopology
open private to_fork from PartnerTetherForks
open private edge policy projected from PartnerCopyForks
open private select descend from PartnerMethyleneWalk
open private ready_walk from PartnerPendantPaths
open private valid_root from PartnerProjectedPaths
open private follow_append from TetraStereo.Engine.RingRawForkExchange
open private follow_reach from TetraStereo.Engine.RingInteriorCarbonRanks

def nearPath (n : Nat) (remote right : Bool) := if remote then itinerary n right else []
def spare (n : Nat) (remote right : Bool) := if remote then side n else start n (!right)

private theorem bonded (n : Nat) (once high remote right : Bool) :
    (0 :: nearPath n remote right ++ List.range' (spare n remote right) (n+4)).IsChain (Linked (molecularGraph n once high)) := by
  let m := molecularGraph n once high
  cases remote with
  | false => exact (arm_edges n once high (!right)).left_of_append
  | true =>
    have initial : (0 :: itinerary n right).IsChain (Linked m) := (to_fork n once high right).left_of_append
    have allSide : (3 :: List.range' (side n) (n+6)).IsChain (Linked m) := by
      apply path_chain
      intro e he
      apply (skeleton n once high).withExplicitHydrogens_oldBond_mem
      simp only [skeleton,List.singleton_append,List.mem_append]
      dsimp [side] at he
      tauto
    have short : (3 :: List.range' (side n) (n+4)).IsChain (Linked m) := by
      apply allSide.prefix
      exact ⟨List.range' (side n+(n+4)) 2,by simp⟩
    simpa [nearPath,spare,itinerary,List.append_assoc] using (List.isChain_cons_split (a := 0) (l₁ := arm n right ++ [2] ++ span n) (c := 3)
      (l₂ := List.range' (side n) (n+4))).mpr ⟨initial,short⟩

private theorem ready_near {n once high remote right t p s}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t)
    (run : RingTwoSidedDonors.follow? (nearPath n remote right) ⟨projected s t,none⟩ = some p) :
    Ready n once high p.tree := by
  let c₀ : Cursor := ⟨projected s t,none⟩
  obtain ⟨rt,valid⟩ := valid_root (PartnerRootTotal.admitted n once high).1 (bound ..) built
  have rid : source c₀.tree = canonicalCenterRoot 0 := by cases t; exact rt
  apply ready_walk (c := c₀) _ (Ready.mk (.projection _ _ valid) (rid ▸ .root) (rid ▸ rfl)
    (by rw [rid]; simp [canonicalCenterRoot]) (by rw [rid]; simp [canonicalCenterRoot])) _ run
  intro a ha
  cases remote <;> cases right <;> simp [nearPath,itinerary,arm,start,span,tether,List.mem_range'_1] at ha <;> omega

/-- The actual spare child's complete key consists of n+3 methylene frames
with a molecular continuation. This covers either donor orientation. -/
theorem physical_spare (n : Nat) (once high remote right s : Bool) {t p}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t)
    (run : RingTwoSidedDonors.follow? (nearPath n remote right) ⟨projected s t,none⟩ = some p) :
    ∃ u tail, u ∈ children p.tree ∧ (source u).atom = spare n remote right ∧
      Realizes (molecularGraph n once high) u (extend (n+3) tail) := by
  let m := molecularGraph n once high
  let c₀ : Cursor := ⟨projected s t,none⟩
  let a := spare n remote right
  let path := nearPath n remote right ++ List.range' a (n+4)
  have nd : (0 :: path).Nodup := by
    cases remote <;> cases right <;> simp [path,a,spare,nearPath,itinerary,arm,start,span,side,tether,
      List.nodup_append,List.nodup_range',List.mem_range'_1] <;> grind
  have inside := bound n once high
  have admit := PartnerRootTotal.admitted n once high
  have raw := real_itinerary m 0 path inside nd (bonded n once high remote right)
  obtain ⟨dst,allWalk,_,_,_⟩ := projected_walk admit inside built edge (policy s) path raw
  have split := allWalk
  rw [show path = nearPath n remote right ++ List.range' a (n+4) from rfl,follow_append,run,Option.bind_some] at split
  let xs := List.range' (a+1) (n+2)
  let last := a+(n+3)
  have steps : List.range' a (n+4) = a :: (xs ++ [last]) := by
    change a :: List.range' (a+1) (n+3) = _
    simp [xs,last,List.range'_concat,Nat.add_assoc,Nat.add_comm 1]
  obtain ⟨u,um,uid,ur,walk⟩ := select (steps ▸ split)
  have spacers (i : Nat) (lo : a ≤ i) (hi : i < a+(n+4)) : Spacer n i := by
    cases remote <;> cases right <;> simp [a,spare,side,start] at lo hi <;> constructor <;> omega
  have here := spacers a (by omega) (by omega)
  have small : (source u).atom < 8*n+35 := by rw [uid]; have := here.2; omega
  have old (v) (hv : v ∈ xs) : Spacer n v := by
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hv
    apply spacers <;> omega
  have lastSp := spacers last (by dsimp [last]; omega) (by dsimp [last]; omega)
  obtain ⟨_,corr,_⟩ := through (c := p.enter u) xs (descend (ready_near built run) um ur small)
    (uid.symm ▸ here) rfl old (by have := lastSp.2; omega) walk
  have tipWalk := allWalk
  have tipPath : path = (nearPath n remote right ++ a :: xs) ++ [last] := by
    simp [path,steps,List.append_assoc]
  rw [tipPath,follow_append] at tipWalk
  obtain ⟨prev,before,finish⟩ := Option.bind_eq_some_iff.mp tipWalk
  obtain ⟨tip,mem,_,_,atTip⟩ := select finish
  have eq : prev.enter tip = dst := Option.some.inj atTip
  subst dst
  obtain ⟨key,read⟩ := PartnerComponentTotal.projected_side_total admit.1 (PartnerRootTotal.supported n once high)
    inside built edge (policy s) (follow_reach _ before) (List.mem_append_right prev.back.toList mem) 1 c₀.tree
  exact ⟨u,_,um,uid,physical (by simpa [xs] using corr) (of_key read)⟩
end PartnerSpareArms
assert_kernel_only PartnerSpareArms.physical_spare

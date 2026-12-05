import PartnerExactDonorDecision

/-! Sharp information lower bound for the production shared-donor comparison. -/
namespace PartnerDonorHorizon
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand RingAlkeneAuxiliary
open PartnerRingTopology PartnerDonorBranches PartnerCorridorOrders PartnerNearForkKeys PartnerPhysicalDonorKeys
open PartnerExactDonorDecision PartnerSortedContexts PartnerMolecularForkDecision
open private stack from TetraStereo.Engine.RingRationalLigand
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private donorPath from PartnerHalogenSpheres

def Returned (n : Nat) (once high right : Bool) (x y : Table) : Prop :=
  let m := molecularGraph n once high
  ∃ t rays, comparisonRoot? m 0 = some t ∧ donorRays? m 0 (donorPath n right) (projected once t) = some rays ∧
    rays.length = 4 ∧ ∃ a ∈ rays, ∃ b ∈ rays, a.atom = incoming n right ∧ b.atom = tether n ∧
      x = mapCanonicalAtomicLayers a.key.rule1a ∧ y = mapCanonicalAtomicLayers b.key.rule1a

private theorem pair (n : Nat) (once high right : Bool) : ∃ x y,
    Returned n once high right (donorRows n high false once x) (donorRows n high true once y) := by
  obtain ⟨t,rs,built,run,four,a,am,b,bm,aid,bid,x,y,ka,kb⟩ := physical_pair n once high once right
  exact ⟨x,y,t,rs,built,run,four,a,am,b,bm,aid,bid,ka.symm,kb.symm⟩

private theorem extend_prefix {a b : Table} {h} (eq : a.take h = b.take h) (k : Nat) :
    (extend k a).take (h+k) = (extend k b).take (h+k) := by
  induction k with
  | zero => exact eq
  | succ k ih =>
    rw [show h+(k+1) = (h+k)+1 by omega]
    simp only [extend,stack_take,List.map_cons,ih]

private theorem remote_prefix (n : Nat) (once : Bool) (a b : Table) :
    (donorRows n false true once a).take (2*n+8) = (donorRows n true true once b).take (2*n+8) := by
  rw [show 2*n+8 = (n+3+1)+(n+4) by omega]
  apply extend_prefix
  change (stack 6 (partnerRows n false true once :: extend (n+3) a :: copies once)).take (n+3+1) =
    (stack 6 (partnerRows n true true once :: extend (n+3) b :: copies once)).take (n+3+1)
  have arms : partnerRows n false true once = partnerRows n true true once := rfl
  simp only [stack_take,List.map_cons,arms,common_prefix (n+3) a b]

private theorem shorter {a b : Table} {h k : Nat} (eq : a.take k = b.take k) (bound : h ≤ k) :
    a.take h = b.take h := by
  simpa only [List.take_take,Nat.min_eq_left bound] using congrArg (List.take h) eq

/-- The F/Br swap leaves both donor inputs indistinguishable at every
earlier depth, and reverses the complete Rule 1a order. -/
theorem hidden (n depth : Nat) (early : depth ≤ 2*n+7) (once right : Bool) :
    ∃ lo ltether hi htether,
      Returned n once false right lo ltether ∧ Returned n once true right hi htether ∧
      lo.take depth = hi.take depth ∧ ltether.take depth = htether.take depth ∧
      compareTable lo ltether = .lt ∧ compareTable hi htether = .gt := by
  obtain ⟨x,y,low⟩ := pair n once false right
  obtain ⟨u,v,high⟩ := pair n once true right
  have l := matched_rows n once false x y
  have h := matched_rows n once true u v
  change FirstGreater 17 _ _ _ at l
  change FirstGreater 35 _ _ _ at h
  have eq := shorter (remote_prefix n once y v) (show depth ≤ 2*n+8 by omega)
  exact ⟨_,_,_,_,low,high,((shorter l.earlier.symm early).trans eq).trans (shorter h.earlier.symm early),
    eq,PartnerForkOrders.reverse_order l.full,h.full⟩

/-- Even with ring size, scaffold and direction fixed for the witness pair,
a comparator of two fixed-length donor prefixes misses one placement. -/
theorem no_fixed_horizon (depth : Nat) (decider : Table → Table → Ordering) (once right : Bool) :
    ∃ n high x y, Returned n once high right x y ∧ decider (x.take depth) (y.take depth) ≠ compareTable x y := by
  obtain ⟨x,y,u,v,low,high,ex,ey,lt,gt⟩ := hidden depth depth (by omega) once right
  by_cases ok : decider (x.take depth) (y.take depth) = compareTable x y
  · exact ⟨depth,true,u,v,high,by rw [← ex,← ey,ok,lt,gt]; decide⟩
  · exact ⟨depth,false,x,y,low,ok⟩

end PartnerDonorHorizon
assert_kernel_only PartnerDonorHorizon.hidden
assert_kernel_only PartnerDonorHorizon.no_fixed_horizon

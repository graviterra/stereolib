import TetraStereo.Engine.RingCyclicOxime

namespace CyclicOximeLaw
open TetraStereo.OneCenter TetraStereo.Engine RingCyclicOxime
open RingMonoalkeneReport.Exocyclic LocalizedGenericMarkedRecalculation
open private AlkylShape.profile_tip from TetraStereo.Engine.RingMonoalkeneReport

/-- An ordinary alkyl arm cannot pass a real imine carbon once its N
neighbor is visible, whether one or both imine copies are represented. -/
theorem real_imine_wins (t k : Nat) (rest : List Nat) :
    compare (chainProfile t [1,1,1]) (chainProfile k (7::rest)) = .lt := by
  induction t generalizing k with
  | zero => cases k <;> rfl
  | succ t ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

/-- For t+1 pendant carbons and k methylenes on a ring arm, the pendant
passes exactly one direction when its length reaches k+1. -/
theorem crossings (t k : Nat) (rest : List Nat) :
    (compare (chainProfile t [1,1,1]) (chainProfile k [0,0,0]) = .gt ∧
     compare (chainProfile t [1,1,1]) (chainProfile k (7::rest)) = .lt) ↔ k < t+1 := by
  rw [chain_priority,real_imine_wins]
  split <;> simp_all

/-- Rows beyond the first strictly unequal row may have any shape. -/
private def stem (t : Nat) (tip : List Nat) (suffix : List (List Nat)) :=
  List.replicate t [6,1,1] ++ tip :: suffix

/-- A saturated carbon tip (methyl, methine or quaternary carbon) crosses
exactly one of the two returns iff its initial methylene stem reaches them. -/
theorem stem_crossing (t k : Nat) (tip n : List Nat) (x y z : List (List Nat))
    (ht : tip = [1,1,1] ∨ tip = [6,6,1] ∨ tip = [6,6,6]) :
    ((compare (stem t tip x) (stem k [0,0,0] y) == .gt) !=
     (compare (stem t tip x) (stem k (7::n) z) == .gt)) = decide (k ≤ t) := by
  induction t generalizing k with
  | zero => cases k <;> rcases ht with rfl | rfl | rfl <;> rfl
  | succ t ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_le_succ_iff]
      exact ih k

theorem tree_crossing (shape : AlkylShape) (k : Nat) (n : List Nat)
    (pendant closure realArm : List (List Nat)) :
    let p := shape.profile
    ((compare (stem p.1 p.2.1 (p.2.2 :: pendant)) (stem k [0,0,0] closure) == .gt) !=
     (compare (stem p.1 p.2.1 (p.2.2 :: pendant)) (stem k (7::n) realArm) == .gt)) =
        decide (k ≤ p.1) :=
  stem_crossing _ _ _ _ _ _ _ (AlkylShape.profile_tip shape).1

def straightOrders (a b tail h : Nat) (crossed : Bool) : Orders :=
  ⟨if crossed then [a,tail,b,h] else [a,b,tail,h],
   if crossed then [b,tail,a,h] else [b,a,tail,h],
   [a,b,tail,h],[b,a,tail,h]⟩

private theorem observations {o : Orders} {m g cis label atom}
    (ok : o.assign? m g cis = some (label,atom)) :
    ∃ a b, readback? g o.firstAux = some a ∧ readback? g o.secondAux = some b ∧
      bondLabel? a b cis = some label ∧
      readback? g (if cis then o.besideFirst else o.besideSecond) = some atom := by
  unfold Orders.assign? at ok
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨z,hz,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨s,hs,done_⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj done_
  exact ⟨a,b,(RingDonorGeometry.stableHand_iff.mp ha).2.1,
    (RingDonorGeometry.stableHand_iff.mp hb).2.1,hz,(RingDonorGeometry.stableHand_iff.mp hs).2.1⟩

/-- For every admitted coordinate frame with these computed orders, the
bond and atom labels correlate exactly according to that single crossing. -/
theorem straight_pair {m g a b tail h crossed cis bond atom}
    (ok : (straightOrders a b tail h crossed).assign? m g cis = some (bond,atom)) :
    (bond = .seqCis) ↔ ((atom = .R) ↔ crossed = false) := by
  obtain ⟨x,y,hx,hy,hz,hs⟩ := observations ok
  cases crossed <;> cases cis <;>
    simp only [straightOrders,if_true,if_false,Bool.false_eq_true] at hx hy hs <;>
    simp only [LocalizedMarkedTerminalGaugeSwap.readback_swap23 g a b tail h,
      LocalizedMarkedTerminalGaugeSwap.readback_swap23 g b a tail h,
      LocalizedMarkedTerminalGaugeSwap.readback_swap12 g a b tail h] at hx hy hs <;>
    cases hbase : readback? g [a,b,tail,h] <;> simp [hbase] at hx hy hs <;>
    subst_vars <;> rename_i base <;> cases base <;> cases bond <;> simp_all [bondLabel?,RS.swap]

def earlyForkOrders (a b tail h : Nat) : Orders :=
  ⟨[tail,a,b,h],[tail,b,a,h],[tail,a,b,h],[tail,b,a,h]⟩

theorem early_fork_pair {m g a b tail h cis bond atom}
    (ok : (earlyForkOrders a b tail h).assign? m g cis = some (bond,atom)) :
    (bond = .seqCis) ↔ (atom = .R) := by
  obtain ⟨x,y,hx,hy,hz,hs⟩ := observations ok
  cases cis <;>
    simp only [earlyForkOrders,if_true,if_false,Bool.false_eq_true,
      LocalizedMarkedTerminalGaugeSwap.readback_swap23 g tail a b h] at hx hy hs <;>
    rw [hx] at hy <;> cases x <;> cases y <;> cases atom <;> cases bond <;> simp_all [bondLabel?,RS.swap]

end CyclicOximeLaw
assert_kernel_only CyclicOximeLaw.real_imine_wins
assert_kernel_only CyclicOximeLaw.stem_crossing
assert_kernel_only CyclicOximeLaw.tree_crossing
assert_kernel_only CyclicOximeLaw.early_fork_pair
assert_kernel_only CyclicOximeLaw.crossings
assert_kernel_only CyclicOximeLaw.straight_pair

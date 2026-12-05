import PartnerMolecularForkDecision

/-! The signed first sphere for every copy-treatment choice at both real partners. -/
namespace PartnerForkOrders
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open PartnerLocalPrefix PartnerSortedContexts PartnerPendantKeys PartnerMolecularForkDecision PartnerRingTopology
open PartnerPendantInventory PartnerPendantPaths
open private stack from TetraStereo.Engine.RingRationalLigand
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private bound from PartnerRingTopology
open private readSide from PartnerComponentTotal

private theorem row_two (n : Nat) (x y : ℚ) (s : Bool) :
    (PartnerMatchedFork.fork n x y (copies s)).take 2 =
      [[([],6)],[([0],8),([1],6)] ++ (if s then [] else [([2],6)])] := by
  unfold PartnerMatchedFork.fork
  rw [show 2 = 1+1 by rfl,stack_take]
  have a : (profile (n+1) x).take 1 = [[([],6)]] := rfl
  have b : (stack 8 [profile (n+2) y]).take 1 = [[([],8)]] := rfl
  simp only [List.map_cons,a,b]
  cases s <;> rfl

private theorem copy_wins (n : Nat) (a b c d : ℚ) :
    FirstGreater 6 1 (PartnerMatchedFork.fork n a b (copies false)) (PartnerMatchedFork.fork n c d (copies true)) := by
  constructor
  · rfl
  · rw [row_two,row_two]; decide
  · rw [row_two,row_two]; decide

open private rule1aValueCompareTrans from TetraStereo.OneCenter.CanonicalRule3Hierarchy

theorem reverse_order {a b : Table} (h : compareTable a b = .gt) : compareTable b a = .lt := by
  letI : Std.TransCmp compareTable := by
    letI : Std.TransCmp compareRule1aValue := rule1aValueCompareTrans
    unfold compareTable compareSparseCanonicalLayers compareSparseCanonicalLayer compareSparseCanonicalEntry compareCanonicalPath
    infer_instance
  rw [Std.OrientedCmp.eq_swap (cmp := compareTable) (a := b) (b := a),h]; rfl

/-- Direct production comparator, including the asymmetric-copy choices. -/
theorem all_policies (n : Nat) (once high s right : Bool) :
    let m := molecularGraph n once high
    ∃ t, comparisonRoot? m 0 = some t ∧ ∃ p q a b,
      let v := projected s t
      RingTwoSidedDonors.follow? (toPartner n false right) ⟨v,none⟩ = some p ∧
      RingTwoSidedDonors.follow? (toPartner n true right) ⟨v,none⟩ = some q ∧
      readSide m (2*m.atomCount+3) 1 v p.tree = some a ∧ readSide m (2*m.atomCount+3) 1 v q.tree = some b ∧
      let d := if s == once then n+2 else 1
      let sign := if (if s == once then high else !s) then Ordering.gt else .lt
      (table a).take d = (table b).take d ∧
      compareTable ((table a).take (d+1)) ((table b).take (d+1)) = sign ∧
      compareSparseCanonicalLayers compareCIPAtomicLabel a.constitutional.rule1a b.constitutional.rule1a = sign := by
  intro m
  obtain ⟨t,built⟩ := PartnerRootTotal.comparison_root n once high 0 (bound ..)
  obtain ⟨p,a,wp,ra,pa⟩ := partner_key n once high right false s built
  obtain ⟨q,b,wq,rb,pb⟩ := partner_key n once high right true s built
  refine ⟨t,built,p,q,a,b,wp,wq,ra,rb,?_⟩
  rw [← compare_projection]
  change _ ∧ _ ∧ compareTable (table a) (table b) = _
  rw [pa,pb]
  have win := PartnerMatchedFork.halogen_placements n (copies once)
  have forward {a b : Table} {z : ℚ} {d : Nat} (h : FirstGreater z d a b) :=
    And.intro h.earlier (And.intro h.ordered h.full)
  have backward {a b : Table} {z : ℚ} {d : Nat} (h : FirstGreater z d a b) :=
    And.intro h.earlier.symm (And.intro (reverse_order h.ordered) (reverse_order h.full))
  cases once <;> cases s <;> cases high
  · exact backward win.2
  · exact forward win.1
  · exact backward (copy_wins n 17 17 9 35)
  · exact backward (copy_wins n 17 17 35 9)
  · exact forward (copy_wins n 9 35 17 17)
  · exact forward (copy_wins n 35 9 17 17)
  · exact backward win.2
  · exact forward win.1

end PartnerForkOrders
assert_kernel_only PartnerForkOrders.all_policies

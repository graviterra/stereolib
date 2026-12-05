import CyclicOximeFaceExchange

namespace CyclicOximeFinalBlock
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine CyclicOximeFaceExchange
open private asymmetric from CyclicOximeFaceExchange
private local instance : Std.TransCmp compareCanonicalBranchKeys :=
  TetraStereo.Examples.CanonicalBranchNaturality.compareCanonicalBranchKeys_transCmp

/-- The first face's atom ranking is determined up to moving the pendant
over the *whole* tied pair. Only the arm orientation and the comparisons
against hydrogen are needed. A third tie is impossible in a strict read. -/
theorem block {key : Nat → CanonicalBranchKey} {a b p h : Nat} {xs : List Nat}
    (nd : [a,b,p,h].Nodup) (perm : xs.Perm [a,b,p,h])
    (sorted : xs.Pairwise (wins key a b)) (tied : compareCanonicalBranchKeys (key a) (key b) = .eq)
    (ah : compareCanonicalBranchKeys (key a) (key h) = .gt)
    (ph : compareCanonicalBranchKeys (key p) (key h) = .gt) :
    xs = [p,a,b,h] ∨ xs = [a,b,p,h] := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,List.nodup_nil] at nd
  have ab := nd.1.1
  have bh : compareCanonicalBranchKeys (key b) (key h) = .gt :=
    (Std.TransCmp.congr_left (c := key h) tied).symm.trans ah
  have unique (ys : List Nat) (yp : ys.Perm [a,b,p,h]) (ysort : ys.Pairwise (wins key a b)) :
      xs = ys := LocalizedMarkedTerminalGaugeSwap.sorted_unique _ (asymmetric ab) _ _
        (perm.trans yp.symm) sorted ysort
  cases cmp : compareCanonicalBranchKeys (key a) (key p) with
  | gt =>
    have bp := (Std.TransCmp.congr_left (c := key p) tied).symm.trans cmp
    right
    apply unique _ (.refl _)
    simp [wins,ah,bh,ph,cmp,bp,tied]
  | lt =>
    have pa := Std.OrientedCmp.gt_of_lt cmp
    have pb := (Std.TransCmp.congr_right (a := key p) tied).symm.trans pa
    left
    apply unique _ ((List.perm_middle (a := p) (l₁ := [a,b]) (l₂ := [h])).symm)
    simp [wins,ah,bh,ph,pa,pb,tied]
  | eq =>
    let R := fun x y => x = y ∨ wins key a b x y ∨ wins key a b y x
    have sym : Symmetric R := fun _ _ w => by rcases w with w|w|w; exact Or.inl w.symm; tauto; tauto
    have all := List.Pairwise.forall_of_forall sym (fun x _ => Or.inl (rfl : x=x))
      (sorted.imp (fun w => Or.inr (Or.inl w) : ∀ {x y}, wins key a b x y → R x y))
    have w := @all a (perm.mem_iff.mpr (by simp)) p (perm.mem_iff.mpr (by simp))
    have rev := Std.OrientedCmp.eq_symm cmp
    simp [R,wins,cmp,rev,nd.1.2.1,Ne.symm nd.1.2.1,Ne.symm nd.2.1.1] at w

end CyclicOximeFinalBlock
assert_kernel_only CyclicOximeFinalBlock.block

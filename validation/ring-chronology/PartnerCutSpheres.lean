import PartnerProjectedPaths

/-! Exact physical distances on the incoming and outgoing sides of a cut. -/
namespace PartnerCutSpheres
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid
open private source children cut from TetraStereo.Engine.RingAlkeneAuxiliary

/-- The specified source occurrence lies exactly this many child edges below the tree root. -/
inductive AtDepth : CanonicalSourceTree → Nat → CanonicalBranchNode → Prop where
  | here (t) : AtDepth t 0 (source t)
  | down {t u d p} (member : u ∈ children t) (rest : AtDepth u d p) : AtDepth t (d+1) p

private theorem split_step {a steps} {c dst : Cursor}
    (walk : RingTwoSidedDonors.follow? (a :: steps) c = some dst) :
    ∃ u ∈ children c.tree, (source u).atom = a ∧ RingTwoSidedDonors.follow? steps (c.enter u) = some dst := by
  unfold RingTwoSidedDonors.follow? at walk
  split at walk <;> try contradiction
  rename_i u chosen
  have found := List.mem_filter.mp (chosen ▸ List.mem_cons_self :
    u ∈ (children c.tree).filter fun z => !(source z).forcedLeaf && (source z).atom == a)
  exact ⟨u,found.1,eq_of_beq (Bool.and_eq_true_iff.mp found.2).2,walk⟩

theorem walk_depth {c dst : Cursor} (steps : List Nat) (walk : RingTwoSidedDonors.follow? steps c = some dst) :
    AtDepth c.tree steps.length (source dst.tree) := by
  induction steps generalizing c with
  | nil => cases walk; exact .here _
  | cons a steps ih =>
    obtain ⟨u,mem,_,rest⟩ := split_step walk
    exact .down mem (ih rest)

theorem outgoing_depth {c dst : Cursor} {a steps}
    (walk : RingTwoSidedDonors.follow? (a::steps) c = some dst) :
    ∃ u ∈ children c.tree, (source u).atom = a ∧ AtDepth u steps.length (source dst.tree) := by
  obtain ⟨u,mem,id,rest⟩ := split_step walk
  exact ⟨u,mem,id,walk_depth _ rest⟩

private theorem carry {c dst : Cursor} (steps : List Nat) (walk : RingTwoSidedDonors.follow? steps c = some dst)
    {b d p} (prev : c.back = some b) (mark : AtDepth b d p) :
    ∃ back, dst.back = some back ∧ AtDepth back (d+steps.length) p := by
  induction steps generalizing c b d with
  | nil => cases walk; exact ⟨_,prev,mark⟩
  | cons a steps ih =>
    obtain ⟨u,_,_,rest⟩ := split_step walk
    have mem : b ∈ children (cut c.tree u c.back) := by simp [cut,children,prev]
    obtain ⟨back,hit,deep⟩ := ih rest rfl (.down mem mark)
    exact ⟨back,hit,by simpa only [List.length_cons,show d+1+steps.length = d+(steps.length+1) by omega] using deep⟩

/-- The backwards component contains the whole other branch at the sum
of the two physical path lengths measured from the entering parent. -/
theorem incoming_depth {c dst other : Cursor} {a b xs ys} (apart : a ≠ b)
    (walk : RingTwoSidedDonors.follow? (a::xs) c = some dst)
    (across : RingTwoSidedDonors.follow? (b::ys) c = some other) :
    ∃ back, dst.back = some back ∧ AtDepth back (ys.length+1+xs.length) (source other.tree) := by
  obtain ⟨u,_,uid,rest⟩ := split_step walk
  obtain ⟨v,vm,vid,deep⟩ := outgoing_depth across
  have ne : v ≠ u := fun e => apart (uid.symm.trans (e ▸ vid))
  have kept : v ∈ children (cut c.tree u c.back) := by
    apply List.mem_append_right c.back.toList (by exact (List.mem_erase_of_ne ne).mpr vm) |>
      (fun h => by simpa only [cut,children,CanonicalSourceForest.toList_ofList] using h)
  exact carry _ rest rfl (.down kept deep)

end PartnerCutSpheres
assert_kernel_only PartnerCutSpheres.incoming_depth
assert_kernel_only PartnerCutSpheres.outgoing_depth

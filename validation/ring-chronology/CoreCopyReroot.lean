import TetraStereo.Engine.RingDonorCentroid

/-! Distinguish moving the root on a fixed occurrence tree from changing
the initial multiple-bond representation. This uses the actual core
projection and the physical edge rotations used by the donor reader. -/
namespace CoreCopyReroot
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingCoreCopies RingCoreDirection RingDonorCentroid
open private toList_mass from TetraStereo.Engine.RingCoreDirection
open private children from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem rootCount (t : CanonicalSourceTree) : nodes t = 1 + ((children t).map nodes).sum := by
  cases t
  simp [nodes,children,toList_mass]

private theorem rotationCount {t u : CanonicalSourceTree} (h : Rotation t u) : nodes t = nodes u := by
  obtain ⟨left,right,_,_,before,after⟩ := h
  change (children t).Perm (right :: children left) at before
  change (children u).Perm (left :: children right) at after
  have b := (before.map nodes).sum_eq
  have a := (after.map nodes).sum_eq
  simp only [List.map_cons,List.sum_cons] at b a
  rw [rootCount t,rootCount u,b,a,rootCount left,rootCount right]
  omega

private theorem rotationsCount {t u : CanonicalSourceTree} (h : Relation.ReflTransGen Rotation t u) :
    nodes t = nodes u := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (rotationCount step)

/-- Projection only deletes nodes. If the total stays fixed, every node,
its construction record and its ordered position stay fixed. -/
private theorem forest_size (inside once : Nat → Nat → Bool) (p : CanonicalBranchNode)
    (cs : CanonicalSourceForest) :
    forestNodes (projectForest inside once p cs) ≤ forestNodes cs ∧
    (forestNodes (projectForest inside once p cs) = forestNodes cs → projectForest inside once p cs = cs) := by
  cases cs with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | cons t rest =>
    obtain ⟨n,kids⟩ := t
    have ⟨bound,rigid⟩ := forest_size inside once p rest
    have unchanged : ∀ t : CanonicalSourceTree,
        forestNodes (.cons t (projectForest inside once p rest)) ≤ forestNodes (.cons t rest) ∧
        (forestNodes (.cons t (projectForest inside once p rest)) = forestNodes (.cons t rest) →
          CanonicalSourceForest.cons t (projectForest inside once p rest) = .cons t rest) := by
      intro t
      simp only [forestNodes,Nat.add_le_add_iff_left,Nat.add_right_inj]
      exact ⟨bound,fun h => by rw [rigid h]⟩
    cases edge : inside p.atom n.atom with
    | false => simpa [projectForest,edge] using unchanged (.node n kids)
    | true =>
      cases tag : n.provenance with
      | realAtom =>
        have ⟨bk,rk⟩ := forest_size inside once n kids
        simp only [projectForest,edge,tag,Bool.not_true,Bool.false_eq_true,if_false,forestNodes,nodes]
        constructor
        · omega
        · intro h
          rw [rk (by omega),rigid (by omega)]
      | multipleBondDuplicate d =>
        cases rem : (once p.atom n.atom && (n.atom == p.parent || !p.history.contains n.atom)) with
        | false => simpa only [projectForest,edge,tag,Bool.not_true,Bool.false_eq_true,if_false,rem] using unchanged (.node n kids)
        | true =>
          simp only [projectForest,edge,tag,Bool.not_true,Bool.false_eq_true,if_false,rem,if_true,forestNodes,nodes]
          exact ⟨by omega,by intro h; omega⟩
      | ringDuplicate d => simpa [projectForest,edge,tag] using unchanged (.node n kids)
      | phantom d => simpa [projectForest,edge,tag] using unchanged (.node n kids)
termination_by sizeOf cs

/-- A projected tree can be obtained by rerooting the original exactly
when the projection itself leaves the entire occurrence tree intact. -/
theorem reroot_iff_unchanged (inside once : Nat → Nat → Bool) (t : CanonicalSourceTree) :
    Relation.ReflTransGen Rotation t (project inside once t) ↔ project inside once t = t := by
  constructor
  · intro h
    have eqn := (rotationsCount h).symm
    obtain ⟨p,cs⟩ := t
    have same := (forest_size inside once p cs).2 (Nat.add_left_cancel (n := 1) eqn)
    simp [project,same]
  · intro h
    rw [h]

end CoreCopyReroot
assert_kernel_only CoreCopyReroot.reroot_iff_unchanged

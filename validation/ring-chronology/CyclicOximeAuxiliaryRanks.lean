import CyclicOximeTerminalInventory
import TetraStereo.Examples.CanonicalBranchNaturality

namespace CyclicOximeAuxiliaryRanks
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary
open CyclicOximeTerminalInventory CyclicOximeSparseStem

/-- Insert the pendant before, between or after the two arms, always
retaining real arm before closure arm and hydrogen last. -/
def ranked {α : Type} (tip : Tip) (t k : Nat) (p r c h : α) : List α :=
  if t < k then if tip == .methyl then [r,c,p,h] else [p,r,c,h] else [r,p,c,h]

private theorem extension (d k : Nat) (s : Layer) (ss : Layers) :
    firstAt d (stem k (s::ss)) (stem k []) = some (d+k,.gt) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [shared_methylene,ih]; simp [Nat.add_comm,Nat.add_left_comm]

private abbrev cmp := compareSparseCanonicalLayers compareCIPAtomicLabel

private local instance : Std.TransCmp cmp := by
  letI := TetraStereo.Examples.CanonicalBranchNaturality.compareCIPAtomicLabel_transCmp
  unfold cmp compareSparseCanonicalLayers compareSparseCanonicalLayer compareSparseCanonicalEntry compareCanonicalPath
  infer_instance

private theorem carbon_higher {a b : Layers} (x : a = atom 6 :: xs) (y : b = [atom 1]) :
    cmp a b = .gt := by subst a b; rfl

def physical (id : Nat) (k : CanonicalRule3Key) : DonorRay := ⟨id,k.constitutional⟩

/-- All six strict comparisons of the four production rays follow from
the three local path certificates and the hydrogen label. -/
theorem ranked_strict {m t k p c r} (tip : Tip) (next : List Nat)
    (pendant : Ray m t tip.labels p) (closure : Ray m k [] c) (realArm : Ray m k (7::next) r)
    (pi ri ci : Nat) (h : DonorRay) (hydrogen : h.key.rule1a = [atom 1]) :
    (ranked tip t k (physical pi p) (physical ri r) (physical ci c) h).Pairwise
      (fun a b => cmp a.key.rule1a b.key.rule1a = .gt) := by
  obtain ⟨hp,hn⟩ := deciding_spheres tip next pendant closure realArm
  obtain ⟨ps,pl⟩ := ray_layers pendant
  obtain ⟨cs,cl⟩ := ray_layers closure
  obtain ⟨rs,rl⟩ := ray_layers realArm
  have rc : cmp r.constitutional.rule1a c.constitutional.rule1a = .gt := by
    rw [show cmp _ _ = _ from (firstAt_order 1 _ _).symm,rl,cl]
    change ((firstAt 2 (stem k (row (7::next)::rs)) (stem k [])).map Prod.snd).getD .eq = .gt
    rw [extension]; rfl
  have pc := (firstAt_order 1 p.constitutional.rule1a c.constitutional.rule1a).symm
  have pr := (firstAt_order 1 p.constitutional.rule1a r.constitutional.rule1a).symm
  rw [hp] at pc
  rw [hn] at pr
  change cmp _ _ = (if t < k then tip.early else .gt) at pc
  change cmp _ _ = (if t < k then tip.early else .lt) at pr
  have ph := carbon_higher pl hydrogen
  have ch := carbon_higher cl hydrogen
  have rh := carbon_higher rl hydrogen
  by_cases early : t < k <;> cases tip <;>
    simp [early,Tip.early] at pc pr <;>
    simp [ranked,physical,early,rc,pc,pr,ph,ch,rh] <;>
    first | exact ⟨Std.OrientedCmp.gt_of_lt pr,Std.OrientedCmp.gt_of_lt pc⟩ | exact Std.OrientedCmp.gt_of_lt pr

/-- The strict permutation returned by the projected molecular reader
is the one derived from the local inventories, in every input order. -/
theorem projected_rank {m t k p c r root path view rays ids} (tip : Tip) (next : List Nat)
    (pendant : Ray m t tip.labels p) (closure : Ray m k [] c) (realArm : Ray m k (7::next) r)
    (pi ri ci : Nat) (h : DonorRay) (hydrogen : h.key.rule1a = [atom 1])
    (read : donorRays? m root path view = some rays)
    (cover : rays.Perm [physical pi p,physical ri r,physical ci c,h])
    (sorted : projectedDonorOrder? m root path view = some ids) :
    ids = ranked tip t k pi ri ci h.atom := by
  let target := ranked tip t k (physical pi p) (physical ri r) (physical ci c) h
  have tr := ranked_strict tip next pendant closure realArm pi ri ci h hydrogen
  obtain ⟨found,order,hf,perm,ok,rfl⟩ := projectedDonorOrder_sound sorted
  rw [read] at hf
  cases hf
  have targetPerm : target.Perm [physical pi p,physical ri r,physical ci c,h] := by
    unfold target ranked
    split <;> (try split) <;> first | exact List.Perm.refl _ | solve_by_elim (maxDepth := 8) [List.Perm.swap,List.Perm.cons,List.Perm.trans,List.Perm.refl]
  have rankedFull := ok.imp (fun w => donorRayBefore_constitution w)
  have targetFull : target.Pairwise (fun a b => compareCanonicalBranchKeys a.key b.key = .gt) := tr.imp (fun w => by
    show compareCanonicalBranchKeys _ _ = .gt
    simp [compareCanonicalBranchKeys,compareLex,Ordering.byKey,show compareSparseCanonicalLayers _ _ _ = .gt from w])
  letI := TetraStereo.Examples.CanonicalBranchNaturality.compareCanonicalBranchKeys_transCmp
  have same : order = target := List.Perm.eq_of_pairwise (fun a b _ _ ab ba => by
    have rev := Std.OrientedCmp.lt_of_gt ab
    rw [ba] at rev
    contradiction) rankedFull targetFull (perm.trans (cover.trans targetPerm.symm))
  rw [same]
  unfold target ranked
  split <;> (try split) <;> rfl

end CyclicOximeAuxiliaryRanks
assert_kernel_only CyclicOximeAuxiliaryRanks.ranked_strict
assert_kernel_only CyclicOximeAuxiliaryRanks.projected_rank

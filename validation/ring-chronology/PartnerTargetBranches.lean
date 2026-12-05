import PartnerPhysicalArms

/-! Complete physical child inventory on the return side of the target double bond. -/
namespace PartnerTargetBranches
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerRingTopology PartnerHydrogenInventory PartnerHalogenSpheres PartnerDepth.Molecules PartnerDonorBranches
open PartnerTetherForks PartnerPendantInventory PartnerPendantPaths
open private child realStep from TetraStereo.Engine.RingEndocyclicCoreCut
open private used_formula coreDegree Block.counts from PartnerHydrogenInventory
open private base_carbon from PartnerCopyForks
open private local_link total_after_expansion from PartnerDonorBranches
open private weighted copies_agree duplicate from PartnerTetherForks

abbrev target := realStep (canonicalCenterRoot 0) 1

private def bonds (n : Nat) : List (Nat × ParsedBondKind) :=
  [(0,.double),(alkeneArm n,.single),(entry n false true,.single)]

private theorem inventory_at_one (n : Nat) (once high : Bool) :
    (inventory (molecularGraph n once high) 1).Perm ((bonds n).map fun (a,k) => (a,k.order)) := by
  let raw := skeleton n once high
  have inside : 1 < raw.atomCount := by rw [show raw.atomCount = _ from (heavy_counts n once high).1]; omega
  have rd := congrArg (fun xs : List Nat => xs[1]?) (all_counts n once high)
  have noH : raw.hydrogenCountAt 1 = 0 := by
    simpa [raw,inside,blocks,Block.counts,List.replicate_succ] using rd
  apply exhaust
  · simp [bonds,entry,base,alkeneArm,ParsedBondKind.order]
  · intro e mem
    obtain ⟨⟨a,k⟩,hit,rfl⟩ := List.mem_map.mp mem
    have old : a < raw.atomCount := by
      rw [show raw.atomCount = _ from (heavy_counts n once high).1]
      simp [bonds,entry,base,alkeneArm] at hit; omega
    have joined := ((fork_inventory n once high a k).2.1).mpr (by
      simp [bonds,entry,base,alkeneArm,Nat.add_assoc] at hit
      grind)
    rcases (expanded_heavy_joined raw 1 a k inside old).mpr joined with he|he <;>
      exact local_link he (by simp [RawBond.connects])
  · change _ = raw.withExplicitHydrogens.incidentBondOrderSum 1
    rw [total_after_expansion _ _ inside,noH,used_formula]
    simp [bonds,ParsedBondKind.order,writtenValence,coreDegree]

private theorem no_oxido {m : RawMolecule} (z : m.atomZAt 0 = 6) : m.isTrigonalPyramidalOxidoRootEdge 0 1 = false := by
  unfold isTrigonalPyramidalOxidoRootEdge
  cases a : m.atomAt? 0 <;> cases b : m.atomAt? 1 <;> try rfl
  rename_i x y
  have num : x.element.atomicNumber = 6 := by simpa [atomZAt,a] using z
  have p : x.element ≠ .P := by intro h; rw [h] at num; contradiction
  have s : x.element ≠ .S := by intro h; rw [h] at num; contradiction
  simp [p,s]

def nodes (n : Nat) (p : CanonicalBranchNode) (back : Nat) (remote suppressed : Bool) :=
  (if suppressed then [] else [duplicate p back]) ++
    [realStep p (first n remote false),realStep p (entry n remote true)]

theorem raw_target (n : Nat) (once high : Bool) :
    ((molecularGraph n once high).canonicalChildren target).Perm (nodes n target 0 false false) := by
  let m := molecularGraph n once high
  let row := (bonds n).map fun (a,k) => (a,k.order)
  have inv : (inventory m 1).Perm row := inventory_at_one ..
  have raw := children_from_inventory m target row rfl inv
  have no := no_oxido (base_carbon n once high (i := 0) (by simp [alkeneArm]))
  change m.isTrigonalPyramidalOxidoRootEdge 0 1 = false at no
  have ord : ∀ e ∈ row, m.canonicalBondOrder target e.1 = e.2 := by
    rintro ⟨a,k⟩ h
    change (if a == 0 && m.isTrigonalPyramidalOxidoRootEdge 0 1 then 1 else m.bondOrder 1 a) = k
    simp only [no,Bool.and_false,Bool.false_eq_true,if_false]
    refine local_order _ _ _ _ ?_ (inv.mem_iff.mpr h) ?_
    · simp [row,bonds,entry,base,alkeneArm,ParsedBondKind.order] at h; omega
    · intro w hw
      have h' := inv.mem_iff.mp hw
      simp [row,bonds,entry,base,alkeneArm,ParsedBondKind.order] at h h'; grind
  rw [copies_agree _ _ _ ord] at raw
  have fresh (v : Nat) (gt : 1 < v) : child target (v,0) = realStep target v := by
    simp [child,target,realStep,canonicalCenterRoot,show v ≠ 0 by omega,show v ≠ 1 by omega]
  have freshA := fresh (alkeneArm n) (by dsimp [alkeneArm]; omega)
  have freshO := fresh (entry n false true) (by dsimp [entry,base,alkeneArm]; omega)
  simpa [nodes,bonds,row,weighted,ParsedBondKind.order,List.erase_cons,show List.range 2 = [0,1] from rfl,
    freshA,freshO,first,offset,base,show child target (0,1) = duplicate target 0 from rfl] using raw

end PartnerTargetBranches
assert_kernel_only PartnerTargetBranches.raw_target

import PartnerComponentTotal

/-! Physical atom paths through sorted and copy-projected source trees. -/
namespace PartnerProjectedPaths
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open RingOccurrenceTreeAgreement RingDonorCentroid
open AuthoritativeCIPCursorSupport AuthoritativeCIPMoleculeCursorRanking
open private source children comparisonRoot? cut from TetraStereo.Engine.RingAlkeneAuxiliary
open private compiled model evaluate_ofList from TetraStereo.Engine.RingOccurrenceTreeAgreement
open private restoreForest from TetraStereo.Engine.RingDonorCentroid
open private advance advance_shape from TetraStereo.Engine.RingEndocyclicClosure
open private realAt real_count from TetraStereo.Engine.RingOccurrenceReachability
open private projected_member from PartnerComponentTotal

private abbrev Mark := CanonicalBranchNode × Prop
private def mark (m : RawMolecule) (p : CanonicalBranchNode) (kids : Multiset Mark) : Mark :=
  (p,kids.map Prod.fst = (m.canonicalChildren p : Multiset _) ∧ ∀ k ∈ kids, k.2)

private def Valid (m : RawMolecule) (t : CanonicalSourceTree) := (evaluate (mark m) t).2
private theorem marked_source (m : RawMolecule) (t : CanonicalSourceTree) :
    (evaluate (mark m) t).1 = source t := by cases t; rfl

private theorem layout {m t} (v : Valid m t) :
    ((children t).map source).Perm (m.canonicalChildren (source t)) ∧
      ∀ u ∈ children t, Valid m u := by
  obtain ⟨p,cs⟩ := t
  have forest := evaluate_ofList (mark m) cs.toList
  rw [restoreForest] at forest
  unfold Valid at v
  simp only [evaluate,forest,mark,Multiset.map_coe,List.map_map,Multiset.coe_eq_coe,Multiset.mem_coe,
    List.forall_mem_map] at v
  exact ⟨by simpa only [Function.comp_def,marked_source] using v.1,v.2⟩

private theorem model_source (m : RawMolecule) (d p) : (model m (mark m) d p).1 = p := by cases d <;> rfl

private theorem model_valid {m : RawMolecule} {root} (well : m.WellFormed) (inside : root < m.atomCount)
    (d : Nat) {p} (g : CanonicalCenterTreeNode m root p) (budget : m.atomCount+1 ≤ p.history.length+d) :
    (model m (mark m) d p).2 := by
  induction d generalizing p with
  | zero =>
    have empty : m.canonicalChildren p = [] := by
      by_contra h
      have live : p.forcedLeaf = false := by cases leaf : p.forcedLeaf <;> simp_all [canonicalChildren]
      have := g.real_history_length_le_atomCount inside well (real_of_forcedLeaf_eq_false live)
      omega
    simp [model,mark,empty]
  | succ d ih =>
    simp [model,mark,Function.comp_def,model_source,List.map_map]
    intro q mem
    exact ih (.child g mem) (by have := child_history_length mem; omega)

private theorem valid_root {m : RawMolecule} (well : m.WellFormed) {root t} (inside : root < m.atomCount)
    (read : comparisonRoot? m root = some t) : source t = canonicalCenterRoot root ∧ Valid m t := by
  obtain ⟨k,built,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨s,tree,eq⟩ := compiled m (mark m) _ _ _ _ built
  by_cases done : k.complete = true
  · simp [done,tree] at rest
    subst t
    refine ⟨(marked_source _ _).symm.trans ((congrArg Prod.fst eq).trans (model_source ..)),?_⟩
    exact (congrArg Prod.snd eq).mpr (model_valid well inside _ .root (by omega))
  · simp [done,guard] at rest

private def keep (core policy : Nat → Nat → Bool) (p q : CanonicalBranchNode) : Bool :=
  match q.provenance with
  | .multipleBondDuplicate _ => !(core p.atom q.atom && policy p.atom q.atom &&
      (q.atom == p.parent || !p.history.contains q.atom))
  | _ => true

private theorem projected_sources (core policy) (p) (cs : CanonicalSourceForest) :
    ((RingCoreCopies.projectForest core policy p cs).toList.map source) =
      (cs.toList.map source).filter (keep core policy p) := by
  cases cs with
  | nil => rfl
  | cons t tail =>
    obtain ⟨q,kids⟩ := t
    have ih := projected_sources core policy p tail
    cases inside : core p.atom q.atom <;> cases tag : q.provenance <;>
      simp [RingCoreCopies.projectForest,CanonicalSourceForest.toList,keep,source,inside,tag,ih]
    split <;> rw [List.filter_cons] <;>
      simp_all [CanonicalSourceForest.toList,source,keep]; grind
termination_by sizeOf cs

/-- A surviving subtree is either untouched or projected with its original
root record. The compiler has fully expanded the original. -/
inductive View (m : RawMolecule) : CanonicalSourceTree → Prop where
  | original {t} (ok : Valid m t) : View m t
  | projection (core policy : Nat → Nat → Bool) {t} (ok : Valid m t) :
      View m (RingCoreCopies.project core policy t)

theorem view_layout {m t} (v : View m t) :
    (∃ retain : CanonicalBranchNode → Bool,
      (∀ q, q.provenance = .realAtom → retain q = true) ∧
      ((children t).map source).Perm ((m.canonicalChildren (source t)).filter retain)) ∧
      ∀ u ∈ children t, View m u := by
  cases v with
  | original ok =>
    have h := layout ok
    exact ⟨⟨fun _ => true,by simp,by simpa using h.1⟩,fun u mem => .original (h.2 u mem)⟩
  | @projection core policy t ok =>
    obtain ⟨p,cs⟩ := t
    have h := layout ok
    refine ⟨⟨keep core policy p,fun q real => by simp [keep,real],?_⟩,?_⟩
    · exact (projected_sources core policy p cs) ▸ h.1.filter _
    · intro u hu
      obtain ⟨z,hz,rfl|rfl⟩ := projected_member core policy p cs u hu
      · exact .original (h.2 _ hz)
      · exact .projection core policy (h.2 _ hz)

private theorem lift_walk {m : RawMolecule} (admit : m.Admissible) {root} (steps : List Nat)
    {p q : CanonicalBranchNode} {c : Cursor} (v : View m c.tree) (same : source c.tree = p)
    (g : CanonicalCenterTreeNode m root p) (real : p.provenance = .realAtom)
    (run : steps.foldlM (advance m) p = some q) :
    ∃ dst, RingTwoSidedDonors.follow? steps c = some dst ∧ source dst.tree = q ∧ View m dst.tree ∧
      (steps ≠ [] → ∃ back, dst.back = some back ∧ (source back).atom = q.parent ∧
        (source back).provenance = .realAtom) := by
  induction steps generalizing c p with
  | nil => cases run; exact ⟨c,rfl,same,v,by simp⟩
  | cons a xs ih =>
    obtain ⟨next,sel,tail⟩ := Option.bind_eq_some_iff.mp (by simpa only [List.foldlM_cons] using run)
    have shape := advance_shape sel
    have mem := List.mem_of_find?_eq_some (show (m.canonicalChildren p).find? _ = some next from sel)
    obtain ⟨⟨ret,retReal,perm⟩,kids⟩ := view_layout v
    rw [same] at perm
    have nl : next.provenance = .realAtom := shape ▸ rfl
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_filter.mpr ⟨mem,retReal _ nl⟩))
    let chosen := (children c.tree).filter (fun z => realAt a (source z))
    have chosenU : u ∈ chosen := List.mem_filter.mpr ⟨hu,by simp [realAt,eq,shape,CanonicalBranchNode.forcedLeaf]⟩
    have limit := real_count admit.1 admit.2 real g.history_head a
    have count := perm.countP_eq (realAt a)
    have small : chosen.length ≤ 1 := by
      change ((children c.tree).filter (fun z => realAt a (source z))).length ≤ 1
      rw [List.countP_map] at count
      rw [← List.countP_eq_length_filter]
      change List.countP (realAt a ∘ source) _ ≤ 1
      rw [count]
      exact le_trans (List.filter_sublist.countP_le) limit
    have one : chosen = [u] := by
      cases hh : chosen with
      | nil => simp [hh] at chosenU
      | cons z zs => cases zs with
        | nil => simpa [hh] using (List.mem_singleton.mp (hh ▸ chosenU)).symm
        | cons => simp [hh] at small
    obtain ⟨dst,walk,target,valid,back⟩ := ih (c := c.enter u) (kids u hu) eq (.child g mem) nl tail
    refine ⟨dst,?_,target,valid,?_⟩
    · change (match chosen with | [t] => RingTwoSidedDonors.follow? xs (c.enter t) | _ => none) = _
      rwa [one]
    · intro _
      by_cases empty : xs = []
      · subst xs
        cases tail
        cases walk
        exact ⟨_,rfl,by change (source c.tree).atom = q.parent; rw [same,shape],
          by change (source c.tree).provenance = .realAtom; rw [same,real]⟩
      · exact back empty

/-- Any raw real itinerary can be followed uniquely, with exact endpoint
identity and incoming physical parent, on every sorted core-copy view. -/
theorem projected_walk {m : RawMolecule} (admit : m.Admissible) {root t}
    (inside : root < m.atomCount) (read : comparisonRoot? m root = some t)
    (core policy) (steps : List Nat) {q}
    (raw : RingChemicalPriority.occurrence? m (root :: steps) = some q) :
    let view := RingCoreCopies.project core policy t
    ∃ c, RingTwoSidedDonors.follow? steps ⟨view,none⟩ = some c ∧ source c.tree = q ∧ View m c.tree ∧
      (steps ≠ [] → ∃ back, c.back = some back ∧ (source back).atom = q.parent ∧
        (source back).provenance = .realAtom) := by
  obtain ⟨eq,v⟩ := valid_root admit.1 inside read
  apply lift_walk admit steps (.projection core policy v) (p := canonicalCenterRoot root) (by cases t; exact eq)
    (.root (center := root)) rfl
  simpa [RingChemicalPriority.occurrence?,inside,advance] using raw

end PartnerProjectedPaths
assert_kernel_only PartnerProjectedPaths.view_layout
assert_kernel_only PartnerProjectedPaths.projected_walk

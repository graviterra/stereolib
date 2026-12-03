import TetraStereo.Engine.RingOccurrenceTreeAgreement

/-! Rerooting and core projection respect independent permutations of all
sibling lists. The represented atom, parent, history and duplicate tag
remain part of the comparison throughout. -/
namespace TetraStereo.Engine.RingSourceTreeTransport
open OneCenter RawMolecule RingOccurrenceTreeAgreement
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children RingAlkeneAuxiliary.cut
  RingAlkeneAuxiliary.incidentAt? from TetraStereo.Engine.RingAlkeneAuxiliary
open private evaluate_ofList from TetraStereo.Engine.RingOccurrenceTreeAgreement
noncomputable section

private def pack (p : CanonicalBranchNode) (xs : Multiset CanonicalSourceTree) : CanonicalSourceTree :=
  .node p (.ofList xs.toList)

def canonical := evaluate pack
def Related (t u : CanonicalSourceTree) := canonical t = canonical u
def RelatedList (xs ys : List CanonicalSourceTree) := (xs.map canonical).Perm (ys.map canonical)

private theorem eval_list {α : Type} (f : CanonicalBranchNode → Multiset α → α) (cs : CanonicalSourceForest) :
    evaluateForest f cs = cs.toList.map (evaluate f) := by
  cases cs with
  | nil => rfl
  | cons t ts => exact congrArg (_ :: ·) (eval_list f ts)

private theorem node_eq (p : CanonicalBranchNode) (cs : CanonicalSourceForest) :
    canonical (.node p cs) = pack p (cs.toList.map canonical : List CanonicalSourceTree) := by
  simp [canonical,evaluate,eval_list]

private theorem related_iff (p q : CanonicalBranchNode) (cs ds : CanonicalSourceForest) :
    Related (.node p cs) (.node q ds) ↔ p=q ∧ RelatedList cs.toList ds.toList := by
  simp only [Related,node_eq,pack,CanonicalSourceTree.node.injEq,RelatedList]
  constructor
  · rintro ⟨eq,h⟩
    refine ⟨eq,?_⟩
    have l := congrArg CanonicalSourceForest.toList h
    simp only [CanonicalSourceForest.toList_ofList] at l
    have m := congrArg (fun xs : List CanonicalSourceTree => (xs : Multiset CanonicalSourceTree)) l
    simpa only [Multiset.coe_toList,Multiset.coe_eq_coe] using m
  · rintro ⟨eq,h⟩
    exact ⟨eq,congrArg (fun m : Multiset CanonicalSourceTree => CanonicalSourceForest.ofList m.toList) (Quot.sound h)⟩

private theorem source_canonical (t : CanonicalSourceTree) :
    RingAlkeneAuxiliary.source (canonical t) = RingAlkeneAuxiliary.source t := by
  cases t; rw [node_eq]; rfl

private def choose (inside once : Nat → Nat → Bool) (p : CanonicalBranchNode)
    (pair : CanonicalSourceTree × CanonicalSourceTree) : Option CanonicalSourceTree :=
  let n := RingAlkeneAuxiliary.source pair.1
  if !inside p.atom n.atom then some pair.1 else
  match n.provenance with
  | .multipleBondDuplicate _ => if once p.atom n.atom && (n.atom == p.parent || !p.history.contains n.atom) then none else some pair.1
  | .realAtom => some pair.2
  | _ => some pair.1

private def pairStep (inside once : Nat → Nat → Bool) (p : CanonicalBranchNode)
    (xs : Multiset (CanonicalSourceTree × CanonicalSourceTree)) :=
  (pack p (xs.map Prod.fst),pack p (xs.filterMap (choose inside once p)))

mutual
  private theorem projection_value (i s : Nat → Nat → Bool) (t : CanonicalSourceTree) :
      evaluate (pairStep i s) t = (canonical t,canonical (RingCoreCopies.project i s t)) := by
    cases t with
    | node p cs =>
      have h := projection_forest i s p cs
      simp only [evaluate,pairStep,RingCoreCopies.project,node_eq,Multiset.map_coe,Multiset.filterMap_coe,h.1,h.2]
  private theorem projection_forest (i s : Nat → Nat → Bool) (p : CanonicalBranchNode) (cs : CanonicalSourceForest) :
      (evaluateForest (pairStep i s) cs).map Prod.fst = cs.toList.map canonical ∧
      (evaluateForest (pairStep i s) cs).filterMap (choose i s p) = (RingCoreCopies.projectForest i s p cs).toList.map canonical := by
    cases cs with
    | nil => exact ⟨rfl,rfl⟩
    | cons t cs =>
      cases t with
      | node n kids =>
        obtain ⟨ha,hb⟩ := projection_forest i s p cs
        simp only [evaluateForest,projection_value i s (.node n kids),List.map_cons,CanonicalSourceForest.toList,ha,true_and]
        have sc : RingAlkeneAuxiliary.source (canonical (.node n kids)) = n := source_canonical _
        simp only [List.filterMap_cons,choose,sc]
        cases x : i p.atom n.atom <;> cases tag : n.provenance <;>
          simp [x,tag,RingCoreCopies.projectForest,RingCoreCopies.project,CanonicalSourceForest.toList,hb]
        by_cases b : s p.atom n.atom = true ∧ (n.atom = p.parent ∨ n.atom ∉ p.history) <;>
          simp [b,CanonicalSourceForest.toList]
end

/-- Every core-copy policy gives equivalent complete projected trees when
the original trees agree under every multiset algebra. -/
theorem project_related (t u : CanonicalSourceTree) (i s : Nat → Nat → Bool)
    (eq : ∀ {α : Type} (f : CanonicalBranchNode → Multiset α → α), evaluate f t = evaluate f u) :
    Related (RingCoreCopies.project i s t) (RingCoreCopies.project i s u) := by
  have h := congrArg Prod.snd (eq (pairStep i s))
  simpa only [projection_value] using h

private theorem forest_related {t u : CanonicalSourceTree} (h : Related t u) :
    RingAlkeneAuxiliary.source t = RingAlkeneAuxiliary.source u ∧
      RelatedList (RingAlkeneAuxiliary.children t) (RingAlkeneAuxiliary.children u) := by
  cases t; cases u; exact (related_iff _ _ _ _).mp h

private def matchAtom (a : Nat) (t : CanonicalSourceTree) : Bool :=
  !(RingAlkeneAuxiliary.source t).forcedLeaf && (RingAlkeneAuxiliary.source t).atom == a

private theorem rel_filter (a : Nat) {xs ys : List CanonicalSourceTree} (h : RelatedList xs ys) :
    RelatedList (xs.filter (matchAtom a)) (ys.filter (matchAtom a)) := by
  have hp := h.filter (matchAtom a)
  simpa only [RelatedList,List.filter_map,Function.comp_def,matchAtom,source_canonical] using hp

private theorem rel_selected {a xs ys x} (h : RelatedList xs ys) (sel : xs.filter (matchAtom a) = [x]) :
    ∃ y, ys.filter (matchAtom a) = [y] ∧ Related x y ∧ x ∈ xs ∧ y ∈ ys := by
  have same := rel_filter a h
  unfold RelatedList at same
  rw [sel,List.map_cons,List.map_nil] at same
  have single := same.symm.eq_singleton
  obtain ⟨y,hy,eq⟩ := List.map_eq_singleton_iff.mp single
  exact ⟨y,hy,eq.symm,List.mem_of_mem_filter (sel ▸ List.mem_singleton_self _),
    List.mem_of_mem_filter (hy ▸ List.mem_singleton_self _)⟩

private theorem rel_erase {x y xs ys} (h : RelatedList xs ys) (eq : Related x y) (hx : x∈xs) (hy : y∈ys) :
    RelatedList (xs.erase x) (ys.erase y) := by
  have h₁ := (List.perm_cons_erase hx).map canonical
  have h₂ := (List.perm_cons_erase hy).map canonical
  have p := (h₁.symm.trans h).trans h₂
  simp only [List.map_cons] at p
  change canonical x = canonical y at eq
  rw [eq] at p
  exact p.cons_inv

private theorem cut_related {t u x y : CanonicalSourceTree} {b c : Option CanonicalSourceTree}
    (roots : Related t u) (child : Related x y) (hx : x ∈ RingAlkeneAuxiliary.children t)
    (hy : y ∈ RingAlkeneAuxiliary.children u) (prev : RelatedList b.toList c.toList) :
    Related (RingAlkeneAuxiliary.cut t x b) (RingAlkeneAuxiliary.cut u y c) := by
  obtain ⟨head,kids⟩ := forest_related roots
  apply (related_iff _ _ _ _).mpr
  refine ⟨head,?_⟩
  simpa only [CanonicalSourceForest.toList_ofList,RelatedList,List.map_append] using prev.append (rel_erase kids child hx hy)

/-- A singleton real-child selection is invariant under sibling permutations,
including the multiplicity check. The returned rays agree as multisets after
each is identified by its entire canonical occurrence tree. -/
theorem incident_related {t u : CanonicalSourceTree} {b c : Option CanonicalSourceTree} (path : List Nat)
    (roots : Related t u) (prev : RelatedList b.toList c.toList) {xs : List CanonicalSourceTree}
    (read : RingAlkeneAuxiliary.incidentAt? path b t = some xs) :
    ∃ ys, RingAlkeneAuxiliary.incidentAt? path c u = some ys ∧ RelatedList xs ys := by
  induction path generalizing t u b c xs with
  | nil =>
    obtain rfl := Option.some.inj read
    exact ⟨_,rfl,by simpa only [RelatedList,List.map_append] using prev.append (forest_related roots).2⟩
  | cons a path ih =>
    simp only [RingAlkeneAuxiliary.incidentAt?] at read
    split at read
    · rename_i x he
      have sel : (RingAlkeneAuxiliary.children t).filter (matchAtom a) = [x] := he
      obtain ⟨y,hy,rel,hx,mem⟩ := rel_selected (forest_related roots).2 sel
      obtain ⟨ys,hr,eq⟩ := ih rel (b := some (RingAlkeneAuxiliary.cut t x b)) (c := some (RingAlkeneAuxiliary.cut u y c))
        (by simpa [RelatedList,Related] using cut_related roots rel hx mem prev) read
      refine ⟨ys,?_,eq⟩
      simp only [RingAlkeneAuxiliary.incidentAt?]
      unfold matchAtom at hy
      rw [hy]; exact hr
    · contradiction

private theorem eval_pack {α : Type} (f : CanonicalBranchNode → Multiset α → α)
    (p : CanonicalBranchNode) (xs : Multiset CanonicalSourceTree) :
    evaluate f (pack p xs) = f p (xs.map (evaluate f)) := by
  simp only [pack,evaluate,evaluate_ofList,← Multiset.map_coe,Multiset.coe_toList]

mutual
  private theorem eval_canonical {α : Type} (f : CanonicalBranchNode → Multiset α → α) (t : CanonicalSourceTree) :
      evaluate f (canonical t) = evaluate f t := by
    cases t with
    | node p cs => simp only [node_eq,eval_pack,Multiset.map_coe,List.map_map,evaluate,eval_list,forest_canonical f cs]
  private theorem forest_canonical {α : Type} (f : CanonicalBranchNode → Multiset α → α) (cs : CanonicalSourceForest) :
      cs.toList.map (evaluate f ∘ canonical) = cs.toList.map (evaluate f) := by
    cases cs with
    | nil => rfl
    | cons t ts => simp [CanonicalSourceForest.toList,eval_canonical f t,forest_canonical f ts]
end

theorem observations {t u : CanonicalSourceTree} (h : Related t u)
    {α : Type} (f : CanonicalBranchNode → Multiset α → α) : evaluate f t = evaluate f u :=
  (eval_canonical f t).symm.trans ((congrArg (evaluate f) h).trans (eval_canonical f u))

theorem list_observations {xs ys : List CanonicalSourceTree} (h : RelatedList xs ys)
    {α : Type} (f : CanonicalBranchNode → Multiset α → α) :
    (xs.map (evaluate f)).Perm (ys.map (evaluate f)) := by
  simpa [List.map_map,Function.comp_def,eval_canonical] using h.map (evaluate f)

end
end TetraStereo.Engine.RingSourceTreeTransport

assert_kernel_only TetraStereo.Engine.RingSourceTreeTransport.project_related
assert_kernel_only TetraStereo.Engine.RingSourceTreeTransport.incident_related
assert_kernel_only TetraStereo.Engine.RingSourceTreeTransport.list_observations

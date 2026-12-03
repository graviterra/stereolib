import TetraStereo.Engine.RingOccurrenceTreeAgreement

/-! The addressed source table of a successful directed component contains
exactly the input occurrences, with their original records and multiplicities. -/
namespace TetraStereo.Engine.RingComponentCensus
open OneCenter RawMolecule RingOccurrenceTreeAgreement
open private RingAlkeneAuxiliary.component? RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children
  RingAlkeneAuxiliary.cut RingAlkeneAuxiliary.EdgeReader from TetraStereo.Engine.RingAlkeneAuxiliary
set_option autoImplicit false

private theorem transpose {α β γ : Type} [AddCommMonoid γ] (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum = (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,List.sum_map_add]

private theorem rows_sum {α β : Type} [AddCommMonoid β] (f : List α → β) (empty : f [] = 0)
    (ls : List (List α)) (n : Nat) (enough : ls.length ≤ n) :
    ((List.range n).map (fun i => f (ls.getD i []))).sum = (ls.map f).sum := by
  induction n generalizing ls with
  | zero => obtain rfl := List.length_eq_zero_iff.mp (by omega : ls.length = 0); rfl
  | succ n ih =>
    cases ls with
    | nil => simp [empty]
    | cons l ls =>
      simp only [List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,List.getD_cons_zero]
      congr 1
      simpa [Function.comp_def,List.getD_cons_succ] using ih ls (by simpa using enough)

private theorem count_bound (cs : List CanonicalBranchKey) (n : Nat) :
    n ≤ cs.foldl (fun d c => max d c.sourceNodes.length) n ∧
    ∀ c ∈ cs, c.sourceNodes.length ≤ cs.foldl (fun d c => max d c.sourceNodes.length) n := by
  induction cs generalizing n with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨big,all⟩ := ih (max n c.sourceNodes.length)
    simp only [List.foldl_cons,List.mem_cons,forall_eq_or_imp]
    exact ⟨by omega,by omega,all⟩

private def total {β : Type} [AddCommMonoid β] (f : CanonicalBranchNode → β) (l : List CanonicalSourceEntry) :=
  (l.map (fun e => f e.2)).sum

private theorem flatSum {α β : Type} [AddCommMonoid β] (l : List α) (g : α → List β) :
    (l.flatMap g).sum = (l.map (fun x => (g x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem merge_total {β : Type} [AddCommMonoid β] (f : CanonicalBranchNode → β) (cs : List CanonicalBranchKey) :
    ((mergeCanonicalSourceChildren cs).map (total f)).sum = (cs.map (fun c => (c.sourceNodes.map (total f)).sum)).sum := by
  let n := canonicalChildLayerCount cs (·.sourceNodes)
  have inner (d : Nat) : total f (cs.zipIdx.flatMap (fun (c,j) => prefixCanonicalSourceLayer j (c.sourceNodes.getD d []))) =
      (cs.map (fun c => total f (c.sourceNodes.getD d []))).sum := by
    have fst : cs.zipIdx.map Prod.fst = cs := List.zipIdx_map_fst ..
    conv => rhs; rw [← fst]
    simp only [total,List.map_flatMap,flatSum,prefixCanonicalSourceLayer,List.map_map,Function.comp_def]
  change (((List.range n).map _).map (total f)).sum = _
  simp only [List.map_map,Function.comp_def,inner]
  rw [transpose]
  congr 1
  apply List.map_congr_left
  intro c hc
  exact rows_sum (total f) rfl _ n ((count_bound cs 0).2 _ hc)

private theorem evaluate_list {α : Type} (f : CanonicalBranchNode → Multiset α → α) (cs : CanonicalSourceForest) :
    evaluateForest f cs = cs.toList.map (evaluate f) := by
  cases cs with
  | nil => rfl
  | cons c cs => simp [evaluateForest,CanonicalSourceForest.toList,evaluate_list f cs]

/-- Filter, count or collect any per-node value in an additive commutative
monoid. The value computed from the public source layers agrees with the
unordered fold of the original component for every successful read. -/
theorem compiled_total {β : Type} [AddCommMonoid β] (value : CanonicalBranchNode → β)
    (m : RawMolecule) (distance : Nat → CanonicalBranchNode → Option Nat) (edge : RingAlkeneAuxiliary.EdgeReader)
    (fuel depth : Nat) (back t : CanonicalSourceTree) (obs : Option CanonicalRule3Observation)
    (k : CanonicalRule3Key) (read : RingAlkeneAuxiliary.component? m distance edge fuel depth back t obs = some k) :
    (k.constitutional.sourceNodes.map (total value)).sum =
      evaluate (fun p cs => value p + cs.sum) t := by
  induction fuel generalizing depth back t obs k with
  | zero => contradiction
  | succ d ih =>
    let step := fun p (cs : Multiset β) => value p + cs.sum
    unfold RingAlkeneAuxiliary.component? at read
    obtain ⟨ks,hks,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rk,hr,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    have root : rk.sourceNodes = [[([],RingAlkeneAuxiliary.source t)]] := by
      unfold canonicalRootKeyAuthoritativeWithRule1b? at hr
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
      cases out
      rfl
    let obsSum := fun (q : CanonicalRule3Key) => (q.constitutional.sourceNodes.map (total value)).sum
    have children (xs : List CanonicalSourceTree) (keys : List CanonicalRule3Key)
        (ok : xs.mapM (fun u => do
          let cut := RingAlkeneAuxiliary.cut t u (some back)
          let mark ← edge (RingAlkeneAuxiliary.source back).atom cut u
          RingAlkeneAuxiliary.component? m distance edge d (depth+1) cut u mark) = some keys) :
        keys.map obsSum = xs.map (evaluate step) := by
      induction xs generalizing keys with
      | nil => cases ok; rfl
      | cons u us inner =>
        rw [List.mapM_cons] at ok
        obtain ⟨q,one,tail⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨qs,rest,done⟩ := Option.bind_eq_some_iff.mp tail
        cases done
        obtain ⟨mark,_,success⟩ := Option.bind_eq_some_iff.mp one
        simp only [List.map_cons,inner _ rest]
        exact congrArg (· :: _) (ih _ _ _ _ _ success)
    have childRows := children _ _ hks
    have reorder := ((sortCanonicalRule3Keys_perm ks).map obsSum).sum_eq
    obtain ⟨p,cs⟩ := t
    simp only [assembleCanonicalRule3Key,assembleCanonicalBranchKey,root,List.map_append,List.sum_append,merge_total,
      List.map_map,Function.comp_def]
    change total value [([],p)] + 0 + ((sortCanonicalRule3Keys ks).map obsSum).sum = evaluate step (.node p cs)
    rw [reorder,childRows]
    simp [step,evaluate,evaluate_list,total,RingAlkeneAuxiliary.children]

end TetraStereo.Engine.RingComponentCensus
assert_kernel_only TetraStereo.Engine.RingComponentCensus.compiled_total

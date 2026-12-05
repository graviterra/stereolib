import TetraStereo.Engine.RingAlkeneDonors

/-! Independence of tetrahedral donor comparisons from the order in
which siblings of the same occurrence are visited. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingDonorTraversal
open OneCenter RingAlkeneDonors RingStereoSiblingPass
open RingRetainedStereoDecision (ArmProfile decide? fourB? accepted seedSign fixedResult)
open RingRetainedChemicalTrace (Framed)
open RingRetainedReferenceGroup (Hit joinHits references)
open RingNestedActivePair (Labels)
open private packProfile siblingOrder siblingOrder_eq profile? Forest.entries Site.labels? rayOrder?
  from TetraStereo.Engine.RingAlkeneDonors
open private atSite under from TetraStereo.Engine.RingRetainedReferenceGroup

/-- The ranked branches are identical. Reference hits carry complete paths
and both multiplicity and hand, but their enumeration may be permuted. -/
structure Same (a b : ArmProfile) : Prop where
  unit : a.unit = b.unit
  hits : a.hits.Perm b.hits
  localR : a.localR = b.localR
  localS : a.localS = b.localS
  lower : a.lower = b.lower
  fixedR : a.fixedR = b.fixedR
  fixedS : a.fixedS = b.fixedS

theorem Same.reflect {a b : ArmProfile} (h : Same a b) : Same a.reflect b.reflect :=
  ⟨h.unit,h.hits,h.localS,h.localR,h.lower,h.fixedS,h.fixedR⟩

theorem Same.decide {a b c d : ArmProfile} (h : Same a b) (j : Same c d) (rev : Bool) :
    decide? a c rev = decide? b d rev := by
  obtain ⟨au,ah,ar,as',al,af,ag⟩ := a
  obtain ⟨bu,bh,br,bs,bl,bf,bg⟩ := b
  obtain ⟨cu,ch,cr,cs,cl,cf,cg⟩ := c
  obtain ⟨du,dh,dr,ds,dl,df,dg⟩ := d
  obtain ⟨rfl,hits₁,rfl,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨rfl,hits₂,rfl,rfl,rfl,rfl,rfl⟩ := j
  simp only [decide?,fourB?,RingRetainedReferenceGroup.references_perm hits₁ rev,
    RingRetainedReferenceGroup.references_perm hits₂ rev]
  rfl

private def fields : List (ArmProfile → Branch) :=
  [ArmProfile.unit,ArmProfile.localR,ArmProfile.localS,ArmProfile.lower,ArmProfile.fixedR,ArmProfile.fixedS]

private def Formed (a : ArmProfile) := ∀ f ∈ fields, Framed 2 (f a).levels

private theorem sorted_framed (xs : List Branch) (h : ∀ x ∈ xs, Framed 2 x.levels) :
    Framed 2 (rows (siblingOrder Branch.shallow xs) (siblingOrder Branch.deep xs)) := by
  simp only [siblingOrder_eq]
  exact rows_framed (legal_order ..).perm (legal_order ..).perm h

private theorem packed_framed (sh de : Nat) (cs : List ArmProfile) (labs : Option Labels)
    (h : ∀ c ∈ cs, Formed c) : Formed (packProfile sh de cs labs) := by
  have row (f : ArmProfile → Branch) (hf : f ∈ fields) := sorted_framed (cs.map f) (by
    rintro _ mem
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    exact h c hc f hf)
  intro f hf
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact row ArmProfile.unit (by simp [fields])
    | exact row ArmProfile.localR (by simp [fields])
    | exact row ArmProfile.localS (by simp [fields])
    | exact row ArmProfile.lower (by simp [fields])
    | exact row ArmProfile.fixedR (by simp [fields])
    | exact row ArmProfile.fixedS (by simp [fields])

private theorem sorted_same {xs ys : List Branch} (h : xs.Perm ys) (formed : ∀ x ∈ xs, Framed 2 x.levels) :
    rows (siblingOrder Branch.shallow xs) (siblingOrder Branch.deep xs) =
    rows (siblingOrder Branch.shallow ys) (siblingOrder Branch.deep ys) := by
  simp only [siblingOrder_eq]
  exact rows_unique (legal_order ..) (legal_order ..)
    ⟨(legal_order _ _).perm.trans h.symm,(legal_order _ _).descending⟩
    ⟨(legal_order _ _).perm.trans h.symm,(legal_order _ _).descending⟩ formed

private theorem packed_same (sh de : Nat) (xs ys zs : List ArmProfile) (labs : Option Labels)
    (aligned : List.Forall₂ Same xs ys) (perm : ys.Perm zs) (formed : ∀ x ∈ xs, Formed x) :
    Same (packProfile sh de xs labs) (packProfile sh de zs labs) := by
  have ranks (f : ArmProfile → Branch) (hf : f ∈ fields) (eq : ∀ a b, Same a b → f a = f b) :
      rows (siblingOrder Branch.shallow (xs.map f)) (siblingOrder Branch.deep (xs.map f)) =
      rows (siblingOrder Branch.shallow (zs.map f)) (siblingOrder Branch.deep (zs.map f)) := by
    have same : xs.map f = ys.map f := by
      clear perm formed
      induction aligned with
      | nil => rfl
      | cons first _ ih => exact congrArg₂ List.cons (eq _ _ first) ih
    apply sorted_same (same ▸ perm.map f)
    rintro _ mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact formed a ha f hf
  have u := ranks ArmProfile.unit (by simp [fields]) (fun _ _ h => h.unit)
  have r := ranks ArmProfile.localR (by simp [fields]) (fun _ _ h => h.localR)
  have s := ranks ArmProfile.localS (by simp [fields]) (fun _ _ h => h.localS)
  have l := ranks ArmProfile.lower (by simp [fields]) (fun _ _ h => h.lower)
  have fr := ranks ArmProfile.fixedR (by simp [fields]) (fun _ _ h => h.fixedR)
  have fs := ranks ArmProfile.fixedS (by simp [fields]) (fun _ _ h => h.fixedS)
  have hits : (xs.flatMap (fun (p : ArmProfile) => under p.unit.deep p.hits)).Perm
       (ys.flatMap (fun p => under p.unit.deep p.hits)) := by
    clear perm formed u r s l fr fs ranks
    induction aligned with
    | nil => rfl
    | cons first _ ih =>
      simp only [List.flatMap_cons]
      apply List.Perm.append _ ih
      rw [first.unit]
      exact first.hits.map _
  constructor
  case hits =>
    change (joinHits labs _).Perm (joinHits labs _)
    unfold joinHits
    apply List.Perm.append_left
    simpa only [List.flatMap_map,Function.comp_def] using hits.trans (perm.flatMap (fun _ _ => List.Perm.refl _))
  all_goals
    dsimp only [packProfile,Id.run,Pure.pure,ArmProfile.localPair,ArmProfile.fixedPair,RingRetainedStereoRefinement.extend]
    simp only [u,r,s,l,fr,fs]

private abbrev Score := Nat × Nat × Nat

private def finish (ranked : List Score) : Option (Option (List Nat)) := do
  if ranked.any (fun r => r.2.2 > 1) then return none
  let ranks := siblingOrder Prod.fst ranked
  let [a,b,c,d] := ranks | none
  guard ([a.1,b.1,c.1,d.1] == [3,2,1,0])
  return some [a.2.1,b.2.1,c.2.1,d.2.1]

private theorem uniquely_sorted {α : Type} [DecidableEq α] {xs ys : List α} (key : α → Nat)
    (perm : xs.Perm ys) (keys : xs.map key = ys.map key) (unique : (xs.map key).Nodup) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact perm.symm.eq_nil.symm
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      have ⟨head,tail⟩ := List.cons.inj keys
      have member := perm.mem_iff.mpr (List.mem_cons_self (a := b) (l := ys))
      rcases List.mem_cons.mp member with eqn | mem
      · subst b
        exact congrArg _ (ih perm.cons_inv tail (List.nodup_cons.mp unique).2)
      · exact False.elim ((List.nodup_cons.mp unique).1 (head ▸ List.mem_map_of_mem (f := key) mem))

private theorem finish_perm {xs ys : List Score} (perm : xs.Perm ys) : finish xs = finish ys := by
  let sorted := siblingOrder (Prod.fst : Score → Nat)
  have sortedPerm : (sorted xs).Perm (sorted ys) := by
    simp only [sorted,siblingOrder_eq]
    exact (legal_order _ _).perm.trans (perm.trans (legal_order _ _).perm.symm)
  have keys : (sorted xs).map Prod.fst = (sorted ys).map Prod.fst := by
    simp only [sorted,siblingOrder_eq]
    exact ((legal_iff _ _ _).mp ⟨(legal_order _ xs).perm.trans perm,(legal_order _ xs).descending⟩).2
  have eqn := perm.any_eq (f := fun r => decide (r.2.2 > 1))
  unfold finish
  rw [eqn]
  split
  · rfl
  · by_cases valid : (sorted xs).map Prod.fst = [3,2,1,0]
    · have same := uniquely_sorted Prod.fst sortedPerm keys (valid ▸ (by decide : [3,2,1,0].Nodup))
      dsimp only [sorted] at same
      rw [same]
    · have invalid : ∀ zs : List Score, zs.map Prod.fst ≠ [3,2,1,0] →
          (match zs with
          | [a,b,c,d] => (do
              guard ([a.1,b.1,c.1,d.1] == [3,2,1,0])
              return some [a.2.1,b.2.1,c.2.1,d.2.1])
          | _ => none : Option (Option (List Nat))) = none := by
        rintro (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | rest⟩⟩⟩⟩) bad <;> try rfl
        change [a.1,b.1,c.1,d.1] ≠ _ at bad
        simp_all [guard]
      exact (invalid _ valid).trans (invalid _ (keys ▸ valid)).symm

private def cmp (cs : List ArmProfile) (rev : Bool) (a b : Ray) : Option Ordering := do
  if a.priority != b.priority then return compare a.priority b.priority
  if a.atom == b.atom then return Ordering.eq
  let x ← cs[← a.child]?
  let y ← cs[← b.child]?
  let res ← if rev then decide? x.reflect y.reflect true else decide? x y false
  return compare res.score 0

private def rank (cs : List ArmProfile) (rev : Bool) (rs : List Ray) (a : Ray) : Option Score := do
  let row ← rs.mapM (cmp cs rev a)
  return (row.count .gt,a.atom,row.count .eq)

private theorem rayOrder_decompose (cs : List ArmProfile) (rev : Bool) (rs : List Ray) :
    rayOrder? cs rev rs = (rs.mapM (rank cs rev rs)).bind finish := rfl

/-- Transport child indices with the siblings they denote. A missing child
remains missing, including an out-of-range child index. -/
def moveRay (index : Nat → Nat) (r : Ray) : Ray := {r with child := r.child.map index}

private theorem cmp_move (index : Nat → Nat) (xs ys : List ArmProfile)
    (slots : ∀ i, Option.Rel Same xs[i]? ys[index i]?) (rev : Bool) (a b : Ray) :
    cmp xs rev a b = cmp ys rev (moveRay index a) (moveRay index b) := by
  let get := fun (ps : List ArmProfile) (r : Ray) => r.child.bind fun i => ps[i]?
  have reads (r : Ray) : Option.Rel Same (get xs r) (get ys (moveRay index r)) := by
    cases h : r.child with
    | none => simp [get,moveRay,h]
    | some i => simpa [get,moveRay,h] using slots i
  let compareHands := fun (x y : ArmProfile) => do
    let res ← if rev then decide? x.reflect y.reflect true else decide? x y false
    return compare res.score 0
  have basic (ps : List ArmProfile) (u v : Ray) :
      cmp ps rev u v = (if u.priority != v.priority then some (compare u.priority v.priority)
        else if u.atom == v.atom then some .eq else do
          let x ← get ps u
          let y ← get ps v
          compareHands x y) := by
    by_cases diff : u.priority != v.priority <;> by_cases equal : u.atom == v.atom <;>
      simp [cmp,diff,equal,get,compareHands,Option.bind_assoc]
  have lift {x x' y y' : Option ArmProfile} (hx : Option.Rel Same x x') (hy : Option.Rel Same y y') :
      x.bind (fun u => y.bind (compareHands u)) = x'.bind (fun u => y'.bind (compareHands u)) := by
    cases hx with
    | none => rfl
    | some left =>
      cases hy with
      | none => rfl
      | some right => cases rev <;> simp [compareHands,left.decide right,left.reflect.decide right.reflect]
  rw [basic,basic]
  exact if_congr Iff.rfl rfl (if_congr Iff.rfl rfl (lift (reads a) (reads b)))

open private mapM_perm from TetraStereo.Engine.RingActivePairs

private theorem mapM_perm_value {α β γ : Type} (f : α → Option β) (x y : List α) (p : x.Perm y)
    (v : List β → Option γ) (same : ∀ a b, a.Perm b → v a = v b) :
    (x.mapM f).bind v = (y.mapM f).bind v := by
  cases hx : x.mapM f with
  | none =>
    cases hy : y.mapM f with
    | none => rfl
    | some ys =>
      obtain ⟨_,bad,_⟩ := mapM_perm p hy
      rw [hx] at bad
      contradiction
  | some xs =>
    obtain ⟨ys,hy,eq⟩ := mapM_perm p.symm hx
    simp [hy,same _ _ eq.symm]

private theorem rank_move (index : Nat → Nat) (xs ys : List ArmProfile)
    (slots : ∀ i, Option.Rel Same xs[i]? ys[index i]?) (rev : Bool) (rs ts : List Ray)
    (p : (rs.map (moveRay index)).Perm ts) (a : Ray) :
    rank xs rev rs a = rank ys rev ts (moveRay index a) := by
  let score := fun (row : List Ordering) => some (row.count .gt,a.atom,row.count .eq)
  change (rs.mapM (cmp xs rev a)).bind score = (ts.mapM (cmp ys rev (moveRay index a))).bind score
  rw [← mapM_perm_value _ _ _ p score (fun x y h => by simp [score,h.count_eq])]
  rw [List.mapM_map]
  exact congrArg (fun f => (rs.mapM f).bind score) (funext (cmp_move index xs ys slots rev a))

private theorem orders_move (index : Nat → Nat) (xs ys : List ArmProfile)
    (slots : ∀ i, Option.Rel Same xs[i]? ys[index i]?) (rev : Bool) (rs ts : List Ray)
    (p : (rs.map (moveRay index)).Perm ts) : rayOrder? xs rev rs = rayOrder? ys rev ts := by
  rw [rayOrder_decompose,rayOrder_decompose]
  rw [← mapM_perm_value _ _ _ p finish (fun _ _ h => finish_perm h),List.mapM_map]
  exact congrArg (fun f => (rs.mapM f).bind finish) (funext (rank_move index xs ys slots rev rs ts p))

inductive SiteOrder (index : Nat → Nat) : Site → Site → Prop where
  | absent : SiteOrder index .absent .absent
  | fixed (o : List Nat) : SiteOrder index (.fixed o) (.fixed o)
  | dependent {rs ts : List Ray} (rays : (rs.map (moveRay index)).Perm ts) :
      SiteOrder index (.dependent rs) (.dependent ts)

private theorem site_same {s t : Site} {index : Nat → Nat} (h : SiteOrder index s t)
    (xs ys : List ArmProfile) (slots : ∀ i, Option.Rel Same xs[i]? ys[index i]?) (read : Hands) :
    Site.labels? read xs s = Site.labels? read ys t := by
  cases h with
  | absent | fixed => rfl
  | dependent p => simp only [Site.labels?,orders_move _ _ _ slots false _ _ p,orders_move _ _ _ slots true _ _ p]

/-- Align the old slots, then permute their storage. The slot correspondence
is checked even at indices outside the list so a missing read stays missing. -/
def Reindexed {α β : Type} (index : Nat → Nat) (rel : α → β → Prop) (xs : List α) (zs : List β) :=
  ∃ ys, List.Forall₂ rel xs ys ∧ ys.Perm zs ∧ ∀ i, ys[i]? = zs[index i]?

private theorem slot_rel {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ r xs ys) (i : Nat) : Option.Rel r xs[i]? ys[i]? := by
  induction h generalizing i with
  | nil => simp
  | cons first _ ih => cases i with
    | zero => exact .some first
    | succ i => exact ih i

private theorem slots_read {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) (i : Nat) : ys[i]? = xs[i]?.bind f := by
  have both := slot_rel (CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ h) i
  generalize xs[i]? = u at both ⊢
  generalize ys[i]? = v at both ⊢
  cases both with
  | none => rfl
  | some eqn => exact eqn.symm

private theorem sequence_rel {α β γ δ : Type} {r : α → β → Prop} {s : γ → δ → Prop}
    (f : α → Option γ) (g : β → Option δ) (each : ∀ a b, r a b → Option.Rel s (f a) (g b))
    {xs : List α} {ys : List β} (h : List.Forall₂ r xs ys) :
    Option.Rel (List.Forall₂ s) (xs.mapM f) (ys.mapM g) := by
  induction h with
  | nil => exact .some .nil
  | cons head _ ih =>
    rw [List.mapM_cons,List.mapM_cons]
    have first := each _ _ head
    generalize f _ = l at first ⊢
    generalize g _ = r at first ⊢
    generalize List.mapM f _ = a at ih ⊢
    generalize List.mapM g _ = b at ih ⊢
    cases first <;> cases ih <;> first | exact .none | exact .some (.cons (by assumption) (by assumption))

private theorem reordered_reads {α β γ δ : Type} {r : α → β → Prop} {s : γ → δ → Prop}
    (f : α → Option γ) (g : β → Option δ) (each : ∀ a b, r a b → Option.Rel s (f a) (g b))
    {xs : List α} {zs : List β} {index} (h : Reindexed index r xs zs) :
    Option.Rel (Reindexed index s) (xs.mapM f) (zs.mapM g) := by
  obtain ⟨ys,first,perm,slots⟩ := h
  have aligned := sequence_rel f g each first
  cases hy : ys.mapM g with
  | none =>
    rw [hy] at aligned
    cases hx : xs.mapM f <;> rw [hx] at aligned <;> cases aligned
    cases hz : zs.mapM g with
    | none => exact .none
    | some values =>
      obtain ⟨_,bad,_⟩ := mapM_perm perm hz
      rw [hy] at bad
      contradiction
  | some middle =>
    rw [hy] at aligned
    obtain ⟨out,hz,order⟩ := mapM_perm perm.symm hy
    rw [hz]
    cases hx : xs.mapM f <;> rw [hx] at aligned
    · cases aligned
    obtain ⟨rows⟩ := aligned
    exact .some ⟨middle,rows,order.symm,fun i => by rw [slots_read hy,slots_read hz,slots]⟩

private abbrev Entry := Nat × Nat × Tree

/-- Independent changes of presentation at each observed occurrence.
Each child retains both through-Rule-3 ranks, and dependent rays follow
the same physical children when their indices change. -/
def Rearranged : Nat → Tree → Tree → Prop
  | 0,_,_ => True
  | d+1,.node s cs,.node t ds => ∃ index, SiteOrder index s t ∧
    Reindexed index (fun (a b : Entry) => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Rearranged d a.2.2 b.2.2)
      (Forest.entries cs) (Forest.entries ds)

private theorem formed_profile (read : Hands) (d sh de : Nat) (t : Tree) (p : ArmProfile)
    (ok : profile? read d sh de t = some p) : Formed p := by
  induction d generalizing t sh de p with
  | zero => contradiction
  | succ d ih =>
    obtain ⟨s,cs⟩ := t
    unfold profile? at ok
    obtain ⟨ps,hps,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨labs,_,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    apply packed_framed
    intro x hx
    obtain ⟨e,_,found⟩ := RingRetainedUnitPass.forOutput hps hx
    exact ih _ _ _ _ found

private theorem profile_transport (read : Hands) (d sh de : Nat) (x y : Tree) (same : Rearranged d x y) :
    Option.Rel Same (profile? read d sh de x) (profile? read d sh de y) := by
  induction d generalizing sh de x y with
  | zero => exact .none
  | succ d ih =>
    obtain ⟨s,cs⟩ := x
    obtain ⟨t,ds⟩ := y
    obtain ⟨index,site,links⟩ := same
    let visit := fun (e : Entry) => profile? read d e.1 e.2.1 e.2.2
    have all := reordered_reads visit visit (fun a b h => by
      obtain ⟨l,r,k⟩ := h
      simpa only [visit,l,r] using ih b.1 b.2.1 _ _ k) links
    unfold profile?
    change Option.Rel Same ((Forest.entries cs).mapM visit >>= _) ((Forest.entries ds).mapM visit >>= _)
    cases h : (Forest.entries cs).mapM visit <;> cases j : (Forest.entries ds).mapM visit <;>
      rw [h,j] at all
    · exact .none
    · cases all
    · cases all
    · obtain ⟨⟨middle,aligned,perm,slots⟩⟩ := all
      have labs := site_same site _ _ (fun i => slots i ▸ slot_rel aligned i) read
      change Option.Rel Same ((Site.labels? read _ s).bind _) ((Site.labels? read _ t).bind _)
      rw [labs]
      cases Site.labels? read _ t
      · exact .none
      apply Option.Rel.some
      apply packed_same _ _ _ middle _ _ aligned perm
      intro c hc
      obtain ⟨e,_,ok⟩ := RingRetainedUnitPass.forOutput h hc
      exact formed_profile _ _ _ _ _ _ ok

/-- Every deciding rule, signed score, exact tie and unavailable result
of the production donor comparator is invariant under reindexing. -/
theorem compare_transport (read : Hands) (d : Nat) {x y u v : Tree}
    (left : Rearranged d x u) (right : Rearranged d y v) :
    compareHands? d x y read = compareHands? d u v read := by
  unfold compareHands?
  have a := profile_transport read d 0 0 x u left
  have b := profile_transport read d 0 0 y v right
  generalize profile? read d 0 0 x = xx at a ⊢
  generalize profile? read d 0 0 y = yy at b ⊢
  generalize profile? read d 0 0 u = uu at a ⊢
  generalize profile? read d 0 0 v = vv at b ⊢
  cases a <;> cases b <;> first | rfl | exact Same.decide (by assumption) (by assumption) false

/-- Choose storage orders independently for the children and the rays of each node. -/
abbrev Schedule := Tree → (n : Nat) → Equiv.Perm (Fin n)

private def shuffle {α : Type} (xs : List α) (p : Equiv.Perm (Fin xs.length)) :=
  List.ofFn (xs.get ∘ p)

private theorem shuffle_perm {α : Type} (xs : List α) (p : Equiv.Perm (Fin xs.length)) :
    (shuffle xs p).Perm xs := by simpa [shuffle] using p.ofFn_comp_perm xs.get

private def newSlot {n : Nat} (p : Equiv.Perm (Fin n)) (i : Nat) :=
  if h : i < n then (p.symm ⟨i,h⟩).val else i

private theorem shuffle_slot {α : Type} (xs : List α) (p : Equiv.Perm (Fin xs.length)) (i : Nat) :
    xs[i]? = (shuffle xs p)[newSlot p i]? := by
  by_cases h : i < xs.length
  · simp [shuffle,newSlot,h,(p.symm ⟨i,h⟩).isLt,Function.comp_def]
  · simp [shuffle,newSlot,h]

private theorem entries_ofList (xs : List Entry) : Forest.entries (Forest.ofList xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a _ ih => simp [Forest.ofList,Forest.entries,ih]

private def reorderSite (rays : Schedule) (t : Tree) (index : Nat → Nat) : Site → Site
  | .absent => .absent
  | .fixed o => .fixed o
  | .dependent rs => .dependent ((shuffle rs (rays t rs.length)).map (moveRay index))

/-- Change both enumerations while moving each dependent selector to its new slot. -/
def present (children rays : Schedule) : Nat → Tree → Tree
  | 0,t => t
  | d+1,t@(.node s cs) =>
    let xs := Forest.entries cs
    let p := children t xs.length
    .node (reorderSite rays t (newSlot p) s) (.ofList ((shuffle xs p).map fun e =>
      (e.1,e.2.1,present children rays d e.2.2)))

theorem present_rearranged (children rays : Schedule) (d : Nat) (t : Tree) :
    Rearranged d t (present children rays d t) := by
  induction d generalizing t with
  | zero => trivial
  | succ d ih =>
    obtain ⟨s,cs⟩ := t
    let t := RingAlkeneDonors.Tree.node s cs
    let xs := Forest.entries cs
    let p := children t xs.length
    let inner := fun (e : Entry) => (e.1,e.2.1,present children rays d e.2.2)
    refine ⟨newSlot p,?_,?_⟩
    · change SiteOrder _ s (reorderSite rays t (newSlot p) s)
      cases s with
      | absent => exact .absent
      | fixed o => exact .fixed o
      | dependent rs => exact .dependent ((shuffle_perm rs _).symm.map _)
    · change Reindexed _ _ xs (Forest.entries (.ofList ((shuffle xs p).map inner)))
      rw [entries_ofList]
      refine ⟨xs.map inner,?_,(shuffle_perm xs p).symm.map inner,?_⟩
      · apply List.forall₂_iff_get.mpr
        refine ⟨by simp,?_⟩
        intro i hi hj
        simp [inner,List.get_eq_getElem,ih]
      · intro i
        simp only [List.getElem?_map,shuffle_slot xs p i]

/-- All four schedules may differ, and the reader can include any missing geometric readings. -/
theorem compare_present (lc lr rc rr : Schedule) (d : Nat) (x y : Tree) (read : Hands) :
    compareHands? d (present lc lr d x) (present rc rr d y) read = compareHands? d x y read :=
  (compare_transport read d (present_rearranged lc lr d x) (present_rearranged rc rr d y)).symm

/-- Present both ligands of a donor endpoint under the supplied orders. -/
def presentEnd (lc lr rc rr : Schedule) : End → End
  | .donors d x y => .donors d (present lc lr d x) (present rc rr d y)
  | e => e

@[simp] theorem first_present (lc lr rc rr : Schedule) (e : End)
    (g : LocalizedGenericMarkedRecalculation.Geometry) :
    (presentEnd lc lr rc rr e).first? g = e.first? g := by
  cases e <;> first | rfl | simp only [presentEnd,End.first?,compareTrees?,compare_present]

end TetraStereo.Engine.RingDonorTraversal
assert_kernel_only TetraStereo.Engine.RingDonorTraversal.compare_transport
assert_kernel_only TetraStereo.Engine.RingDonorTraversal.compare_present

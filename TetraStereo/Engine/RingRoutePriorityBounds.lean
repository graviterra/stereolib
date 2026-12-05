import TetraStereo.Engine.RingCorePriorityDirection

/-! Strict Rule 1a ligand priorities over families of core routes. -/
namespace TetraStereo.Engine.RingRoutePriorityBounds
open OneCenter RawMolecule RingRationalLigand RingCorePrefix RingEndocyclicClosure
open private table value key_data raw_tip tip_pair leaf_nil from TetraStereo.Engine.RingCorePrefix
open private project instTransCmpTableCompareTable from TetraStereo.Engine.RingRationalLigand
open private pruned_pair from TetraStereo.Engine.RingCorePriorityDirection
open private take_table strict_take from TetraStereo.Engine.RingCoreDistance
open private plain from TetraStereo.Engine.RingConstitutionalBoundary
open private expand child from TetraStereo.Engine.RingEndocyclicCoreCut

private local instance tableTrans : Std.TransCmp compareTable := instTransCmpTableCompareTable

/-- Below an entered core, order and repetitions in the atom history affect
duplicate provenance but never its projected rational Rule 1a label. -/
private theorem table_congr (m : RawMolecule) (fuel : Nat) (l r : CanonicalBranchNode)
    (atom : l.atom = r.atom) (parent : l.parent = r.parent)
    (visited : ∀ w, w ∈ l.history ↔ w ∈ r.history)
    (dl : 3 ≤ l.history.length) (dr : 3 ≤ r.history.length)
    (stop : l.forcedLeaf = r.forcedLeaf) (label : value m l = value m r) :
    table m fuel l = table m fuel r := by
  induction fuel generalizing l r with
  | zero => simp only [table,label]
  | succ f ih =>
    simp only [table,label]
    congr 1
    cases live : r.forcedLeaf with
    | true =>
      rw [leaf_nil (stop.trans live),leaf_nil live]
    | false =>
      have same : m.canonicalChildCopies l = m.canonicalChildCopies r := by
        simp only [canonicalChildCopies,plain dl,plain dr,atom,parent]
      rw [expand m l (stop.trans live),expand m r live,← same,List.map_map,List.map_map]
      apply List.map_congr_left
      intro s _
      apply ih (child l s) (child r s) rfl atom
      · intro w
        simp only [child,List.mem_cons,visited]
      · simp only [child,List.length_cons]; omega
      · simp only [child,List.length_cons]; omega
      · by_cases copy : s.2 = 0 <;> by_cases hit : s.1 ∈ l.history <;>
          simp [child,CanonicalBranchNode.forcedLeaf,copy,← visited,hit]
      · by_cases copy : s.2 = 0 <;> by_cases hit : s.1 ∈ l.history <;>
          simp [child,value,canonicalRule1aLabelAuthoritative?,copy,← visited,hit,atom]

private theorem tip_congr (m : RawMolecule) (f p v : Nat) {xs ys : List Nat}
    (nx : xs ≠ []) (ny : ys ≠ [])
    (mem : ∀ w, w ∈ v::p::xs ↔ w ∈ v::p::ys) :
    table m f (tip v p xs) = table m f (tip v p ys) := by
  apply table_congr m f (tip v p xs) (tip v p ys) rfl rfl mem _ _ rfl rfl
  · cases xs <;> simp_all [tip]
  · cases ys <;> simp_all [tip]

/-- The repeated attachment atom selects entered bond orders without
adding any new visited atom. The mask can be a union or intersection
that is not itself a bonded route. -/
def masked (m : RawMolecule) (fuel p v : Nat) (mask : List Nat) : Table :=
  table m fuel (tip v p (p::mask))

/-- More blocked atoms weakly lower an entered ligand, even when the two
masks have no common order, repeat atoms, or include the ligand atom. -/
theorem masked_antitone (m : RawMolecule) (fuel p v : Nat) {lo hi : List Nat}
    (inc : lo ⊆ hi) : (compareTable (masked m fuel p v lo) (masked m fuel p v hi)).isGE := by
  let extra := hi.filter (· != v)
  have pair := tip_pair (m := m) (older := p::lo) (p := p) (extra := extra)
    (show v ∉ extra by simp [extra]) (Or.inl (by simp))
  have ge := pruned_pair fuel pair
  have same := tip_congr m fuel p v (xs := (p::lo) ++ extra) (ys := p::hi)
    (by simp) (by simp) (by
      intro w
      by_cases eq : w = v
      · subst w; simp
      · simp [extra,eq]
        have sub : w ∈ lo → w ∈ hi := fun h => inc h
        tauto)
  rw [same] at ge
  exact ge

/-- Required and allowed atoms preceding an attachment in traversal order.
Membership alone defines coverage. -/
structure Masks where
  required : List Nat
  allowed : List Nat
  deriving Repr

def Masks.Covers (b : Masks) (past : List Nat) : Prop :=
  b.required ⊆ past ∧ past ⊆ b.allowed

private def freshTable (m : RawMolecule) (f p v : Nat) := table m f (tip v p [])

/-- A crossing of the two extremal tables is sufficient for every
entered route. The fresh singleton is checked in its own entry mode. -/
def dominates (m : RawMolecule) (b : Masks) (f p a c : Nat) : Bool :=
  (b.required.all b.allowed.contains) &&
  (b.allowed.isEmpty || compareTable (masked m f p a b.allowed)
    (masked m f p c b.required) == .gt) &&
  (!b.required.isEmpty || compareTable (freshTable m f p a) (freshTable m f p c) == .gt)

private def view (m : RawMolecule) (f p a : Nat) (past : List Nat) : Table :=
  if past.isEmpty then freshTable m f p a else masked m f p a past

private theorem view_take (m : RawMolecule) (f big p a : Nat) (le : f ≤ big) (past : List Nat) :
    (view m big p a past).take (f+1) = view m f p a past := by
  cases past <;> apply take_table m f big le

private theorem actual (m : RawMolecule) (past : List Nat) (p v f : Nat)
    {x : CanonicalBranchKey} (ok : armKey? m (past ++ [p]) v = some x) (budget : f ≤ m.atomCount+1) :
    (project x).take (f+1) =
      view m f p v past := by
  obtain ⟨built,_⟩ := raw_tip past ok
  rw [(key_data _ _ _ _ _ built).1,take_table _ _ _ budget]
  cases past with
  | nil => rfl
  | cons h t =>
    apply tip_congr m f p v (by simp) (by simp)
    intro w
    simp [or_comm,or_left_comm]

private theorem dominates_view {m : RawMolecule} {b : Masks} {f p a c : Nat}
    (cert : dominates m b f p a c = true) (past : List Nat) (covered : b.Covers past) :
    compareTable (view m f p a past) (view m f p c past) = .gt := by
  obtain ⟨⟨_,entered⟩,fresh⟩ := Bool.and_eq_true_iff.mp cert |>.imp_left Bool.and_eq_true_iff.mp
  cases past with
  | nil =>
    have empty : b.required = [] := List.eq_nil_of_subset_nil covered.1
    simpa [empty] using fresh
  | cons h t =>
    have ne : b.allowed ≠ [] := fun e => by have := covered.2 (show h ∈ h::t by simp); simp_all
    have gap : compareTable (masked m f p a b.allowed) (masked m f p c b.required) = .gt := by
      simpa [ne] using entered
    exact Std.TransCmp.gt_of_isGE_of_gt (cmp := compareTable) (masked_antitone _ _ _ _ covered.2)
      (Std.TransCmp.gt_of_gt_of_isGE gap (masked_antitone _ _ _ _ covered.1))

private theorem dominates_full {m : RawMolecule} {b : Masks} {f p a c : Nat}
    (cert : dominates m b f p a c = true) (past : List Nat) (covered : b.Covers past)
    (budget : f ≤ m.atomCount+1) :
    compareTable (view m (m.atomCount+1) p a past) (view m (m.atomCount+1) p c past) = .gt := by
  have prefixOrder := dominates_view cert past covered
  rw [← view_take _ _ _ _ a budget,← view_take _ _ _ _ c budget] at prefixOrder
  exact (strict_take _ (f+1) _ _ (fun h => Ordering.noConfusion (h.symm.trans prefixOrder))).trans prefixOrder

private theorem actual_full {m : RawMolecule} (past : List Nat) (p v : Nat)
    {x : CanonicalBranchKey} (ok : armKey? m (past ++ [p]) v = some x) :
    project x = view m (m.atomCount+1) p v past := by
  obtain ⟨built,_⟩ := raw_tip past ok
  have eq := (key_data _ _ _ _ _ built).1
  have taken := actual m past p v (m.atomCount+1) ok (le_refl _)
  rwa [eq,take_table _ _ _ (le_refl _),← eq] at taken

/-- A positive certificate for two extremal masks lifts to a strict
full production comparison for every covered successful pair of arms. -/
theorem dominates_sound {m : RawMolecule} {b : Masks} {f p a c : Nat}
    (cert : dominates m b f p a c = true) (past : List Nat) (covered : b.Covers past)
    (budget : f ≤ m.atomCount+1) {x y : CanonicalBranchKey}
    (hx : armKey? m (past ++ [p]) a = some x) (hy : armKey? m (past ++ [p]) c = some y) :
    rule1a x y = .gt := by
  change compareSparseCanonicalLayers compareCIPAtomicLabel _ _ = .gt
  rw [← compare_projection]
  change compareTable (project x) (project y) = .gt
  rw [actual_full _ _ _ hx,actual_full _ _ _ hy]
  exact dominates_full cert past covered budget

/-- Earlier atoms of a simple bonded route ending at p. Both competitors
remain exterior, so the same history can be used for their comparison. -/
def IsRoute (m : RawMolecule) (allowed : List Nat) (p a c : Nat) (past : List Nat) : Prop :=
  past ⊆ allowed ∧ past.Nodup ∧ p ∉ past ∧ a ∉ past ∧ c ∉ past ∧
    (past ++ [p]).IsChain (fun u v => 0 < m.bondOrder u v)

private def nextAtoms (m : RawMolecule) (allowed : List Nat) (p a c : Nat) (past : List Nat) :=
  allowed.filter fun w => !(p::a::c::past).contains w && 0 < m.bondOrder w (past.headD p)

private theorem route_step {m allowed p a c w past} :
    IsRoute m allowed p a c (w::past) ↔
      w ∈ nextAtoms m allowed p a c past ∧ IsRoute m allowed p a c past := by
  have edge : ((w::past) ++ [p]).IsChain (fun u v => 0 < m.bondOrder u v) ↔
      0 < m.bondOrder w (past.headD p) ∧ (past ++ [p]).IsChain (fun u v => 0 < m.bondOrder u v) := by
    cases past <;> simp
  simp [IsRoute,List.cons_subset,nextAtoms]
  grind

private def wins (m : RawMolecule) (p a c : Nat) (past : List Nat) : Prop :=
  compareTable (view m (m.atomCount+1) p a past) (view m (m.atomCount+1) p c past) = .gt

private instance {m p a c past} : Decidable (wins m p a c past) :=
  inferInstanceAs (Decidable (_ = Ordering.gt))

/-- Test a whole set of routes at a shallow depth. If that is inconclusive,
check the current real route at full depth and extend it along unused bonds. -/
private def search (m : RawMolecule) (allowed : List Nat) (p a c : Nat)
    (skip : List Nat → Bool) (test : List Nat → Prop) [DecidablePred test] :
    Nat → List Nat → Option (List Nat)
  | n,past =>
    if skip past then none
    else if ¬ test past then some past
    else match n with
      | 0 => none
      | k+1 => (nextAtoms m allowed p a c past).findSome? fun w =>
          search m allowed p a c skip test k (w::past)

/-- Find a failing extension of a fixed starting history. The caller supplies
the per-route comparison and a sufficient test for skipping all extensions. -/
def findFailingRoute (m : RawMolecule) (allowed : List Nat) (p a c : Nat)
    (skip : List Nat → Bool) (test : List Nat → Prop) [DecidablePred test] (base : List Nat) :=
  search m allowed p a c skip test allowed.length base

/-- Return an actual permitted history at which a fails to beat c under
Rule 1a, including a tie. A missing witness certifies all simple bonded
histories using the allowed atoms. The probe controls only pruning cost. -/
def counterexample? (m : RawMolecule) (allowed : List Nat) (p a c probe : Nat) : Option (List Nat) :=
  findFailingRoute m allowed p a c (fun past => dominates m ⟨past,allowed⟩ (min probe (m.atomCount+1)) p a c)
    (wins m p a c) []

private def reaches (m : RawMolecule) (allowed : List Nat) (p a c : Nat) :
    Nat → List Nat → List Nat → Prop
  | 0,past,dest => past = dest
  | n+1,past,dest => past = dest ∨ ∃ w ∈ nextAtoms m allowed p a c past,
      reaches m allowed p a c n (w::past) dest

private theorem reaches_self {m allowed p a c} (n) (past) : reaches m allowed p a c n past past := by
  cases n <;> simp [reaches]

private theorem reaches_route {m allowed p a c} {n past dest}
    (h : reaches m allowed p a c n past dest) (valid : IsRoute m allowed p a c past) :
    IsRoute m allowed p a c dest ∧ past ⊆ dest := by
  induction n generalizing past with
  | zero => cases h; exact ⟨valid,List.Subset.refl _⟩
  | succ n ih =>
    rcases h with rfl | ⟨w,hw,h⟩
    · exact ⟨valid,List.Subset.refl _⟩
    obtain ⟨legal,inc⟩ := ih h (route_step.mpr ⟨hw,valid⟩)
    exact ⟨legal,fun i hi => inc (List.mem_cons_of_mem _ hi)⟩

private theorem reach_append {m allowed p a c} (n) (pre past : List Nat)
    (le : pre.length ≤ n) (legal : IsRoute m allowed p a c (pre ++ past)) :
    reaches m allowed p a c n past (pre ++ past) := by
  induction n generalizing pre past with
  | zero =>
    have nil : pre = [] := List.length_eq_zero_iff.mp (by omega)
    subst pre; rfl
  | succ n ih =>
    rcases List.eq_nil_or_concat pre with rfl | ⟨pre,w,rfl⟩
    · exact reaches_self _ _
    · simp only [List.concat_eq_append,List.append_assoc,List.singleton_append] at legal ⊢
      have peel (xs t : List Nat) (ok : IsRoute m allowed p a c (xs ++ t)) :
          IsRoute m allowed p a c t := by
        induction xs with
        | nil => exact ok
        | cons x xs hi => exact hi (route_step.mp ok).2
      have valid := peel pre (w::past) legal
      exact Or.inr ⟨w,(route_step.mp valid).1,ih pre _ (by simpa using le) legal⟩

private theorem search_spec {m allowed p a c} (skip : List Nat → Bool) (test : List Nat → Prop) [DecidablePred test]
    (sound : ∀ past dest, skip past = true → IsRoute m allowed p a c dest → past ⊆ dest → test dest)
    (n : Nat) (past : List Nat) (legal : IsRoute m allowed p a c past) :
    match search m allowed p a c skip test n past with
    | some dest => reaches m allowed p a c n past dest ∧ ¬ test dest
    | none => ∀ dest, reaches m allowed p a c n past dest → test dest := by
  induction n generalizing past with
  | zero =>
    by_cases cert : skip past = true
    · rw [search,if_pos cert]
      intro dest eq
      cases eq
      exact sound _ _ cert legal (List.Subset.refl _)
    rw [search,if_neg cert]
    by_cases win : test past
    · rw [if_neg (not_not.mpr win)]
      intro dest eq; cases eq; exact win
    · rw [if_pos win]
      exact ⟨rfl,win⟩
  | succ n ih =>
    by_cases cert : skip past = true
    · rw [search,if_pos cert]
      intro dest hr
      have ⟨valid,inc⟩ := reaches_route hr legal
      exact sound _ _ cert valid inc
    rw [search,if_neg cert]
    by_cases win : ¬ test past
    · rw [if_pos win]
      exact ⟨Or.inl rfl,win⟩
    · rw [if_neg win]
      let f := fun w => search m allowed p a c skip test n (w::past)
      cases found : (nextAtoms m allowed p a c past).findSome? f with
      | none =>
        change ∀ dest, reaches m allowed p a c (n+1) past dest → test dest
        intro dest hr
        rcases hr with rfl | ⟨w,hw,hr⟩
        · exact of_not_not win
        · have spec := ih (w::past) (route_step.mpr ⟨hw,legal⟩)
          have absent := List.findSome?_eq_none_iff.mp found w hw
          change search m allowed p a c skip test n (w::past) = none at absent
          rw [absent] at spec
          exact spec _ hr
      | some dest =>
        obtain ⟨w,hw,hit⟩ := List.exists_of_findSome?_eq_some found
        have spec := ih (w::past) (route_step.mpr ⟨hw,legal⟩)
        change search m allowed p a c skip test n (w::past) = some dest at hit
        rw [hit] at spec
        exact ⟨Or.inr ⟨w,hw,spec.1⟩,spec.2⟩

private theorem reaches_suffix {m allowed p a c} {n past dest}
    (h : reaches m allowed p a c n past dest) : past <:+ dest := by
  induction n generalizing past with
  | zero => cases h; exact List.suffix_refl _
  | succ n ih =>
    rcases h with rfl | ⟨w,_,h⟩
    · exact List.suffix_refl _
    · exact (show past <:+ w::past from ⟨[w],rfl⟩).trans (ih h)

/-- Exact finite search on simple bonded routes, including prescribed
suffixes. The optimization is justified only on routes that extend the
current visited set; no symmetry assumption on the comparison is required. -/
theorem findFailingRoute_spec {m allowed p a c} (skip : List Nat → Bool) (test : List Nat → Prop)
    [DecidablePred test]
    (sound : ∀ past dest, skip past = true → IsRoute m allowed p a c dest → past ⊆ dest → test dest)
    (base : List Nat) (legal : IsRoute m allowed p a c base) :
    match findFailingRoute m allowed p a c skip test base with
    | some dest => IsRoute m allowed p a c dest ∧ base <:+ dest ∧ ¬ test dest
    | none => ∀ dest, IsRoute m allowed p a c dest → base <:+ dest → test dest := by
  have spec := search_spec skip test sound allowed.length base legal
  rw [← findFailingRoute] at spec
  cases out : findFailingRoute m allowed p a c skip test base with
  | some dest =>
    rw [out] at spec
    exact ⟨(reaches_route spec.1 legal).1,reaches_suffix spec.1,spec.2⟩
  | none =>
    rw [out] at spec
    rintro dest valid ⟨pre,rfl⟩
    have le := (valid.2.1.subperm valid.1).length_le
    exact spec _ (reach_append _ _ _ (by simp only [List.length_append] at le; omega) valid)

private theorem root_spec (m : RawMolecule) (allowed : List Nat) (p a c probe : Nat) :
    match counterexample? m allowed p a c probe with
    | some past => IsRoute m allowed p a c past ∧ ¬ wins m p a c past
    | none => ∀ past, IsRoute m allowed p a c past → wins m p a c past := by
  have legal : IsRoute m allowed p a c [] := by simp [IsRoute]
  have spec := findFailingRoute_spec
    (fun past => dominates m ⟨past,allowed⟩ (min probe (m.atomCount+1)) p a c) (wins m p a c)
    (fun _ dest cert route inc => dominates_full cert dest ⟨inc,route.1⟩ (min_le_right ..)) [] legal
  rw [← counterexample?] at spec
  cases out : counterexample? m allowed p a c probe with
  | some dest => rw [out] at spec; exact ⟨spec.1,spec.2.2⟩
  | none => rw [out] at spec; exact fun dest valid => spec dest valid (by simp)

open private path_key from TetraStereo.Engine.RingCorePrefix

/-- Complete production keys exist for both exterior ligands on every
simple permitted route in the constitutional graph domain. -/
theorem route_keys {m : RawMolecule} {allowed : List Nat} {p a c : Nat}
    (admit : m.Admissible) (valence : m.ValenceOK)
    (matching : AuthoritativeCIPMancudeTotality.LocalizedMancudeKekuleAdmissible m)
    (bounds : ∀ v ∈ p::a::c::allowed, v < m.atomCount)
    (edges : 0 < m.bondOrder p a ∧ 0 < m.bondOrder p c) (different : p ≠ a ∧ p ≠ c) (past : List Nat) (ok : IsRoute m allowed p a c past)
    (v : Nat) (hv : v = a ∨ v = c) : ∃ x, armKey? m (past ++ [p]) v = some x := by
  obtain ⟨subset,nd,hp,ha,hc,chain⟩ := ok
  apply path_key admit valence matching
  · rw [List.nodup_append]
    rcases hv with rfl | rfl <;> simp_all <;> grind
  · intro w hw
    rcases List.mem_append.mp hw with old | last
    · exact bounds w (by simp [subset old])
    · rcases hv with rfl | rfl <;> simp_all <;> grind
  · rw [List.isChain_append_cons_cons]
    exact ⟨chain,by rcases hv with rfl | rfl <;> simp_all,by simp⟩

/-- On the admitted graph domain the search is exact for the production
Rule 1a comparator. A failure supplies two complete keys on a real bonded
route. A success certifies the physical ligand a on every such route. -/
theorem all_routes (m : RawMolecule) (allowed : List Nat) (p a c probe : Nat)
    (admit : m.Admissible) (valence : m.ValenceOK)
    (matching : AuthoritativeCIPMancudeTotality.LocalizedMancudeKekuleAdmissible m)
    (bounds : ∀ v ∈ p::a::c::allowed, v < m.atomCount)
    (edges : 0 < m.bondOrder p a ∧ 0 < m.bondOrder p c) (different : p ≠ a ∧ p ≠ c) :
    match counterexample? m allowed p a c probe with
    | some past => IsRoute m allowed p a c past ∧ ∃ x y,
        armKey? m (past ++ [p]) a = some x ∧ armKey? m (past ++ [p]) c = some y ∧ rule1a x y ≠ .gt
    | none => ∀ past, IsRoute m allowed p a c past → Senior m (past ++ [p]) a c := by
  have keys := route_keys admit valence matching bounds edges different
  have equiv (past) {x y} (hx : armKey? m (past ++ [p]) a = some x) (hy : armKey? m (past ++ [p]) c = some y) :
      rule1a x y = .gt ↔ wins m p a c past := by
    change compareSparseCanonicalLayers compareCIPAtomicLabel _ _ = .gt ↔ _
    rw [← compare_projection]
    change compareTable (project x) (project y) = .gt ↔ _
    rw [actual_full _ _ _ hx,actual_full _ _ _ hy]
    rfl
  have spec := root_spec m allowed p a c probe
  cases got : counterexample? m allowed p a c probe with
  | none =>
    rw [got] at spec
    intro past valid
    obtain ⟨x,hx⟩ := keys past valid a (.inl rfl)
    obtain ⟨y,hy⟩ := keys past valid c (.inr rfl)
    exact ⟨x,y,hx,hy,(equiv past hx hy).mpr (spec past valid)⟩
  | some past =>
    rw [got] at spec
    obtain ⟨x,hx⟩ := keys past spec.1 a (.inl rfl)
    obtain ⟨y,hy⟩ := keys past spec.1 c (.inr rfl)
    exact ⟨spec.1,x,y,hx,hy,fun h => spec.2 ((equiv past hx hy).mp h)⟩

/-- The probe depth changes speed only. For a fixed candidate senior,
absence of a counterexample is necessary and sufficient for strict Rule 1a
seniority at every permitted physical route. -/
theorem uniform_iff (m : RawMolecule) (allowed : List Nat) (p a c probe : Nat)
    (admit : m.Admissible) (valence : m.ValenceOK)
    (matching : AuthoritativeCIPMancudeTotality.LocalizedMancudeKekuleAdmissible m)
    (bounds : ∀ v ∈ p::a::c::allowed, v < m.atomCount)
    (edges : 0 < m.bondOrder p a ∧ 0 < m.bondOrder p c) (different : p ≠ a ∧ p ≠ c) :
    counterexample? m allowed p a c probe = none ↔
      ∀ past, IsRoute m allowed p a c past → Senior m (past ++ [p]) a c := by
  have spec := all_routes m allowed p a c probe admit valence matching bounds edges different
  cases got : counterexample? m allowed p a c probe with
  | none => rw [got] at spec; exact iff_of_true rfl spec
  | some past =>
    rw [got] at spec
    obtain ⟨route,x,y,hx,hy,failed⟩ := spec
    refine iff_of_false (by simp) ?_
    intro all
    obtain ⟨u,v,hu,hv,strict⟩ := all past route
    rw [hx] at hu; rw [hy] at hv
    cases hu; cases hv; exact failed strict

/-- A senior-first pair certified over all simple bonded histories of the
attachment for which both ligands remain exterior. -/
def orderedPair? (m : RawMolecule) (p q probe : Nat) : Option (Nat × Nat) :=
  match (m.writtenNeighbors p).erase q with
  | [a,c] =>
    if (counterexample? m (List.range m.atomCount) p a c probe).isNone then some (a,c)
    else if (counterexample? m (List.range m.atomCount) p c a probe).isNone then some (c,a)
    else none
  | _ => none

theorem orderedPair_certificate {m : RawMolecule} {p q probe a c : Nat}
    (got : orderedPair? m p q probe = some (a,c)) :
    counterexample? m (List.range m.atomCount) p a c probe = none := by
  unfold orderedPair? at got
  split at got
  · split at got
    · rename_i yes
      cases got
      simpa using yes
    · split at got
      · rename_i yes
        cases got
        simpa using yes
      · contradiction
  · contradiction

open RingMonoalkeneReport
/-- Monocyclic monoalkene report using strict Rule 1a priorities certified
across every simple core history at each end. A policy-sensitive or tied
end yields no assignment. Small-ring omission follows the existing reader. -/
def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (probe : Nat) :
    Option RingEndocyclicReport.Reading := do
  guard (supported m && g.positions.length == m.atomCount)
  let axis ← RingEndocyclicReport.axis? m
  match ← BlueBookP93.Cyclic.MonocyclicDoubleBondPolicy axis.path.length 1 with
  | .permanentlyOmit => return .omitted
  | .requireEZ =>
    let (a,c) ← orderedPair? m axis.p axis.q probe
    let (x,y) ← orderedPair? m axis.q axis.p probe
    let cis ← Exocyclic.cisArm? (fun v => g.positions[v]?) axis.p axis.q a c x y
    return .assigned (if cis then .Z else .E)

/-- The selected pair wins on every covered route on which the production
keys exist. The all_routes theorem supplies existence on the graph domain. -/
def AlwaysSenior (m : RawMolecule) (p a c : Nat) : Prop :=
  ∀ past, IsRoute m (List.range m.atomCount) p a c past →
    ∀ x y, armKey? m (past ++ [p]) a = some x → armKey? m (past ++ [p]) c = some y → rule1a x y = .gt

private theorem pair_senior {m p q probe a c} (got : orderedPair? m p q probe = some (a,c)) :
    AlwaysSenior m p a c := by
  have spec := root_spec m (List.range m.atomCount) p a c probe
  rw [orderedPair_certificate got] at spec
  intro past route x y hx hy
  change compareSparseCanonicalLayers compareCIPAtomicLabel _ _ = .gt
  rw [← compare_projection]
  change compareTable (project x) (project y) = .gt
  rw [actual_full _ _ _ hx,actual_full _ _ _ hy]
  exact spec past route

/-- A reported E/Z uses the actual ring, orientation, and two physical
ligand pairs with the same Rule 1a priorities on every simple core route. -/
theorem assigned_certificate {m : RawMolecule} {g : SpatialConfiguration} {probe : Nat} {d : AlkeneEZ}
    (got : fromRaw? m g probe = some (.assigned d)) :
    ∃ (axis : RingEndocyclicReport.Axis) (a c x y : Nat), axis.Realizes m ∧ 8 ≤ axis.path.length ∧
      AlwaysSenior m axis.p a c ∧ AlwaysSenior m axis.q x y ∧
      Exocyclic.cisArm? (fun i => g.positions[i]?) axis.p axis.q a c x y = some (d == .Z) := by
  cases guardOK : (supported m && g.positions.length == m.atomCount) with
  | false => simp [fromRaw?,guardOK,guard] at got
  | true =>
    cases ha : RingEndocyclicReport.axis? m with
    | none => simp [fromRaw?,guardOK,guard,ha] at got
    | some axis =>
      cases hp : BlueBookP93.Cyclic.MonocyclicDoubleBondPolicy axis.path.length 1 with
      | none => simp [fromRaw?,guardOK,guard,ha,hp] at got
      | some policy =>
        cases policy with
        | permanentlyOmit => simp [fromRaw?,guardOK,guard,ha,hp] at got
        | requireEZ =>
          have size := (BlueBookP93.Cyclic.monocyclicDoubleBondPolicy_eq_requireEZ_iff _ _).mp hp
          cases hl : orderedPair? m axis.p axis.q probe with
          | none => simp [fromRaw?,guardOK,guard,ha,hp,hl] at got
          | some left =>
            obtain ⟨a,c⟩ := left
            cases hr : orderedPair? m axis.q axis.p probe with
            | none => simp [fromRaw?,guardOK,guard,ha,hp,hl,hr] at got
            | some right =>
              obtain ⟨x,y⟩ := right
              refine ⟨axis,a,c,x,y,RingEndocyclicReport.axis_sound ha,by omega,pair_senior hl,pair_senior hr,?_⟩
              cases hg : Exocyclic.cisArm? (fun i => g.positions[i]?) axis.p axis.q a c x y with
              | none => simp [fromRaw?,guardOK,guard,ha,hp,hl,hr,hg] at got
              | some cis => cases cis <;> cases d <;> simp_all [fromRaw?,guard]
end TetraStereo.Engine.RingRoutePriorityBounds
assert_kernel_only TetraStereo.Engine.RingRoutePriorityBounds.masked_antitone
assert_kernel_only TetraStereo.Engine.RingRoutePriorityBounds.dominates_sound
assert_kernel_only TetraStereo.Engine.RingRoutePriorityBounds.all_routes
assert_kernel_only TetraStereo.Engine.RingRoutePriorityBounds.uniform_iff
assert_kernel_only TetraStereo.Engine.RingRoutePriorityBounds.orderedPair_certificate
assert_kernel_only TetraStereo.Engine.RingRoutePriorityBounds.assigned_certificate

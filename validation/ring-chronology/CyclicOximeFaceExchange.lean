import CyclicOximeRelabeling
import TetraStereo.Examples.CanonicalBranchNaturality

/-! Reversing a single constitutional tiebreak exchanges exactly its two rays. -/
namespace CyclicOximeFaceExchange
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingCyclicOxime
open RingMonoalkeneReport.Exocyclic
open private atomOrder? tied? compile? from TetraStereo.Engine.RingCyclicOxime
open private faceSkeleton? carbons hydrogens trace? trace_segment from TetraStereo.Engine.RingMonoalkeneReport
open CyclicOximeCorrelation

private local instance : Std.TransCmp compareCanonicalBranchKeys :=
  TetraStereo.Examples.CanonicalBranchNaturality.compareCanonicalBranchKeys_transCmp

/-- Descending constitutional priority with a strict tie preference for u over v. -/
def wins (key : Nat → CanonicalBranchKey) (u v a b : Nat) : Prop :=
  compareCanonicalBranchKeys (key a) (key b) = .gt ∨
    (compareCanonicalBranchKeys (key a) (key b) = .eq ∧ a = u ∧ b = v)

private theorem asymmetric {key u v} (ne : u ≠ v) (a b) :
    wins key u v a b → wins key u v b a → False := by
  have rev := Std.OrientedCmp.eq_swap (cmp := compareCanonicalBranchKeys) (a := key b) (b := key a)
  unfold wins
  cases h : compareCanonicalBranchKeys (key a) (key b) <;> simp_all
  grind

private theorem wins_swap {key u v} (tie : compareCanonicalBranchKeys (key u) (key v) = .eq) (a b) :
    wins key v u (Equiv.swap u v a) (Equiv.swap u v b) ↔ wins key u v a b := by
  have same (n : Nat) : compareCanonicalBranchKeys (key (Equiv.swap u v n)) (key n) = .eq := by
    by_cases hu : n = u
    · subst n; simpa using Std.OrientedCmp.eq_symm tie
    by_cases hv : n = v
    · subst n; simpa using tie
    rw [Equiv.swap_apply_of_ne_of_ne hu hv]
    exact Std.ReflCmp.compare_self
  have cmp := (Std.TransCmp.congr_left (c := key (Equiv.swap u v b)) (same a)).trans
    (Std.TransCmp.congr_right (a := key a) (same b))
  have left : Equiv.swap u v a = v ↔ a = u := by simpa only [Equiv.swap_apply_left] using ((Equiv.swap u v).injective.eq_iff (a := a) (b := u))
  have right : Equiv.swap u v b = u ↔ b = v := by simpa only [Equiv.swap_apply_right] using ((Equiv.swap u v).injective.eq_iff (a := b) (b := v))
  simp only [wins,cmp,left,right]

private theorem swap_facts {xs : List Nat} (nd : xs.Nodup) {u v : Nat} (ne : u ≠ v)
    (hu : u ∈ xs) (hv : v ∈ xs) :
    (xs.map (Equiv.swap u v)).Perm xs ∧
    permutationIsEven (xs.map (Equiv.swap u v)) ≠ permutationIsEven xs := by
  let tail := (xs.erase u).erase v
  have vMem : v ∈ xs.erase u := (List.mem_erase_of_ne ne.symm).mpr hv
  have perm : xs.Perm (u::v::tail) := (List.perm_cons_erase hu).trans ((List.perm_cons_erase vMem).cons u)
  have fresh := perm.nodup_iff.mp nd
  have identical : tail.map (Equiv.swap u v) = tail := by
    conv_rhs => rw [← List.map_id tail]
    apply List.map_congr_left
    intro a mem
    simp only [List.nodup_cons,List.mem_cons,not_or] at fresh
    exact Equiv.swap_apply_of_ne_of_ne (fun h => fresh.1.2 (h ▸ mem)) (fun h => fresh.2.1 (h ▸ mem))
  have swapped : (u::v::tail).map (Equiv.swap u v) = v::u::tail := by simp [identical]
  have pm := perm.map (Equiv.swap u v)
  rw [swapped] at pm
  refine ⟨pm.trans ((List.Perm.swap u v tail).trans perm.symm),?_⟩
  have parity := relative_parity_relabel (Equiv.swap u v) (Equiv.swap u v).injective perm
  rw [swapped] at parity
  have adj : permutationIsEven (v::u::tail) ≠ permutationIsEven (u::v::tail) := by
    rcases lt_or_gt_of_ne ne with h|h <;> simp [permutationIsEven,inversionCount,h,Nat.not_lt_of_ge h.le] <;> omega
  revert parity adj
  cases permutationIsEven (xs.map (Equiv.swap u v)) <;> cases permutationIsEven xs <;>
    cases permutationIsEven (v::u::tail) <;> cases permutationIsEven (u::v::tail) <;> decide

/-- The exchanged rays occupy consecutive ranks. Other branches may precede or
follow the two rays at any depth in the constitutional comparison. -/
def AdjacentExchange (xs ys : List Nat) : Prop :=
  ∃ pre a b post, a ≠ b ∧ xs = pre ++ a :: b :: post ∧ ys = pre ++ b :: a :: post

private theorem consecutive {key u v xs} (tie : compareCanonicalBranchKeys (key u) (key v) = .eq)
    (ne : u ≠ v) (hu : u ∈ xs) (hv : v ∈ xs) (sorted : xs.Pairwise (wins key u v)) :
    ∃ pre post, xs = pre ++ u :: v :: post := by
  obtain ⟨pre,rest,rfl⟩ := List.append_of_mem hu
  have ⟨_,inside,cross⟩ := List.pairwise_append.mp sorted
  have vu : v ∉ pre := fun mem => asymmetric ne u v (Or.inr ⟨tie,rfl,rfl⟩)
    (cross v mem u List.mem_cons_self)
  have vr : v ∈ rest := by simpa [vu,Ne.symm ne] using hv
  cases rest with
  | nil => contradiction
  | cons x post =>
    by_cases eqn : x = v
    · subst x; exact ⟨pre,post,rfl⟩
    have vp : v ∈ post := (List.mem_cons.mp vr).resolve_left (Ne.symm eqn)
    have ux := (List.pairwise_cons.mp inside).1 x List.mem_cons_self
    have xv := (List.pairwise_cons.mp (List.pairwise_cons.mp inside).2).1 v vp
    have xu : x ≠ u := by rintro rfl; exact asymmetric ne _ _ ux ux
    have high : compareCanonicalBranchKeys (key u) (key x) = .gt :=
      ux.resolve_right fun h => eqn h.2.2
    have low : compareCanonicalBranchKeys (key x) (key v) = .gt :=
      xv.resolve_right fun h => xu h.2.1
    have strict := Std.TransCmp.gt_trans high low
    rw [tie] at strict
    contradiction

private theorem adjacent_map {xs ys u v} (ne : u ≠ v) (nd : xs.Nodup)
    (pos : ∃ pre post, xs = pre ++ u :: v :: post) (row : xs.map (Equiv.swap u v) = ys) :
    AdjacentExchange xs ys := by
  obtain ⟨pre,post,rfl⟩ := pos
  have h := List.nodup_append.mp nd
  have same (l : List Nat) (avoid : ∀ x ∈ l, x ≠ u ∧ x ≠ v) : l.map (Equiv.swap u v) = l := by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun x mem => Equiv.swap_apply_of_ne_of_ne (avoid x mem).1 (avoid x mem).2
  have left := same pre (fun x hx => ⟨h.2.2 x hx u (by simp),h.2.2 x hx v (by simp)⟩)
  have fresh := h.2.1
  simp only [List.nodup_cons,List.mem_cons,not_or] at fresh
  have right := same post (fun _ hx => ⟨fun e => fresh.1.2 (e ▸ hx),fun e => fresh.2.1 (e ▸ hx)⟩)
  exact ⟨pre,u,v,post,ne,rfl,by simpa [left,right] using row.symm⟩

/-- Two successful strict rankings with opposite preferences in the only
permitted constitutional tie differ by exchanging precisely those two IDs. -/
private theorem sorted_exchange {key u v xs ys} (tie : compareCanonicalBranchKeys (key u) (key v) = .eq)
    (ne : u ≠ v) (hu : u ∈ xs) (hv : v ∈ xs) (nd : xs.Nodup) (perm : xs.Perm ys)
    (first : xs.Pairwise (wins key u v)) (second : ys.Pairwise (wins key v u)) :
    xs.map (Equiv.swap u v) = ys ∧ permutationIsEven xs ≠ permutationIsEven ys := by
  obtain ⟨mapped,odd⟩ := swap_facts nd ne hu hv
  have sorted : (xs.map (Equiv.swap u v)).Pairwise (wins key v u) :=
    List.pairwise_map.mpr (first.imp fun {_ _} h => (wins_swap tie _ _).mpr h)
  have eqn := LocalizedMarkedTerminalGaugeSwap.sorted_unique _ (asymmetric ne.symm) _ _ (mapped.trans perm) sorted second
  exact ⟨eqn,eqn ▸ Ne.symm odd⟩

/-- At any arity, flipping the sole allowed tiebreak reverses one adjacent
pair in the two successful rankings. The constitutional keys may tie on
different representations of the same priority. -/
theorem single_tie_exchange {key u v xs ys} (tie : compareCanonicalBranchKeys (key u) (key v) = .eq)
    (ne : u ≠ v) (hu : u ∈ xs) (hv : v ∈ xs) (nd : xs.Nodup) (perm : xs.Perm ys)
    (first : xs.Pairwise (wins key u v)) (second : ys.Pairwise (wins key v u)) :
    (xs.map (Equiv.swap u v) = ys ∧ permutationIsEven xs ≠ permutationIsEven ys) ∧ AdjacentExchange xs ys := by
  have sort := sorted_exchange tie ne hu hv nd perm first second
  exact ⟨sort,adjacent_map ne nd (consecutive tie ne hu hv first) sort.1⟩

private theorem atom_sorted {m f first ids} (fallback : CanonicalBranchKey)
    (hit : atomOrder? m f first = some ids) :
    ids.Pairwise (wins (fun n => (RingMonoalkeneReport.key? m f.center n).getD fallback)
      (if first then f.armA else f.armB) (if first then f.armB else f.armA)) := by
  unfold atomOrder? at hit
  obtain ⟨keyed,keys,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨row,picked,out⟩ := Option.bind_eq_some_iff.mp rest
  cases out
  have perm := List.mem_permutations'.mp (List.mem_of_find?_eq_some picked)
  have members (p : Nat × CanonicalBranchKey) (mem : p ∈ row) :
      RingMonoalkeneReport.key? m f.center p.1 = some p.2 := by
    obtain ⟨a,_,got⟩ := RingRetainedUnitPass.forOutput keys (perm.mem_iff.mp mem)
    obtain ⟨k,h,out⟩ := Option.bind_eq_some_iff.mp got
    cases out
    exact h
  have strict := List.find?_some picked
  simp only [decide_eq_true_eq] at strict
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ strict
  intro a b ha hb before
  unfold wins
  dsimp only
  rw [members a ha,members b hb]
  cases first <;> cases c : compareCanonicalBranchKeys a.2 b.2 <;> simp [c] at before ⊢ <;> exact before

private theorem carbon_bound {m : RawMolecule} {n} (h : m.atomZAt n = 6) : n < m.atomCount := by
  by_contra! bad
  have o : m.atomAt? n = none := by
    rw [atomAt?,RingHydrogenCompletion.listGet?_eq_getElem?]
    exact List.getElem?_eq_none bad
  simp [atomZAt,o] at h

private theorem segment_endpoint {m prev n path stop last} (rows : m.WrittenNeighborExact)
    (seg : MethyleneSegment m prev n path stop) (carbon : m.atomZAt n = 6)
    (endAtom : path.getLast? = some last) : last ∈ m.writtenNeighbors stop := by
  induction seg with
  | stop => contradiction
  | @step prev n next stop path two fw child ih =>
    have member : next ∈ carbons m n := List.mem_of_mem_erase (by rw [fw]; simp : next ∈ (carbons m n).erase prev)
    have ⟨near,z⟩ := List.mem_filter.mp member
    have zn : m.atomZAt next = 6 := beq_iff_eq.mp z
    cases path with
    | cons a rest => exact ih zn (by simpa using endAtom)
    | nil =>
      cases child
      simp only [List.getLast?_singleton,Option.some.injEq] at endAtom
      subst last
      have hn := carbon_bound carbon
      have hf := carbon_bound zn
      apply ((WrittenNeighborExact.at m rows ⟨next,hf⟩).2.2 ⟨n,hn⟩).mpr
      rw [m.bondOrder_symm]
      exact ((WrittenNeighborExact.at m rows ⟨n,hn⟩).2.2 ⟨next,hf⟩).mp near

private theorem skeleton_arms {m p n f k} (rows : m.WrittenNeighborExact)
    (hit : faceSkeleton? m p n = some (f,k)) :
    f.armA ∈ m.writtenNeighbors f.center ∧ f.armB ∈ m.writtenNeighbors f.center ∧ f.armA ≠ f.armB := by
  unfold faceSkeleton? at hit
  split at hit <;> try contradiction
  rename_i a b arms
  obtain ⟨⟨pa,c⟩,ha,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨pb,d⟩,hb,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,equal,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,nodup,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨x,hx,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y,hy,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  have ze (v : Nat) (mem : v ∈ [a,b]) : m.atomZAt v = 6 := by
    rw [← arms] at mem
    exact beq_iff_eq.mp (List.mem_filter.mp (List.mem_of_mem_erase mem)).2
  simp [guard] at equal
  have full : ([p,n,c] ++ pa ++ pb).Nodup := by
    simpa [guard,and_assoc] using nodup
  obtain ⟨⟨rfl,_⟩,_⟩ := equal
  exact ⟨segment_endpoint rows (trace_segment _ _ _ _ _ _ ha) (ze a (by simp)) hx,
    segment_endpoint rows (trace_segment _ _ _ _ _ _ hb) (ze b (by simp)) hy,
    (List.nodup_append.mp full).2.2 x (List.mem_append_right _ (List.mem_of_getLast? hx))
      y (List.mem_of_getLast? hy)⟩

open private atom_physical aux_physical from CyclicOximeCorrelation

/-- The two roots in the C=N comparison determine opposite directions of
the same tiebreak in the atom-rooted comparison. -/
private theorem at_site {m f first xs ys} (nd : (m.writtenNeighbors f.center).Nodup)
    (tie : tied? m f.center f.armA f.armB = true)
    (arms : f.armA ∈ m.writtenNeighbors f.center ∧ f.armB ∈ m.writtenNeighbors f.center ∧ f.armA ≠ f.armB)
    (left : atomOrder? m f first = some xs) (right : atomOrder? m f (!first) = some ys) :
    (xs.map (Equiv.swap f.armA f.armB) = ys ∧ permutationIsEven xs ≠ permutationIsEven ys) ∧ AdjacentExchange xs ys := by
  cases ha : RingMonoalkeneReport.key? m f.center f.armA with
  | none => simp [tied?,ha] at tie
  | some ka =>
    cases hb : RingMonoalkeneReport.key? m f.center f.armB with
    | none => simp [tied?,ha,hb] at tie
    | some kb =>
      simp [tied?,ha,hb] at tie
      let key := fun n => (RingMonoalkeneReport.key? m f.center n).getD ka
      have equal : compareCanonicalBranchKeys (key f.armA) (key f.armB) = .eq := by simpa [key,ha,hb] using tie
      have lx := atom_physical left
      have perm := lx.trans (atom_physical right).symm
      have a := lx.mem_iff.mpr arms.1
      have b := lx.mem_iff.mpr arms.2.1
      have ndx := lx.nodup_iff.mpr nd
      cases first with
      | true => exact single_tie_exchange equal arms.2.2 a b ndx perm (atom_sorted ka left) (atom_sorted ka right)
      | false =>
        rw [Equiv.swap_comm f.armA f.armB]
        exact single_tie_exchange (Std.OrientedCmp.eq_symm equal) arms.2.2.symm b a ndx perm
          (atom_sorted ka left) (atom_sorted ka right)

private def Exchanged (f : RingCyclicOxime.Frame) : Prop :=
  AdjacentExchange f.orders.besideFirst f.orders.besideSecond ∧
    permutationIsEven f.orders.besideFirst ≠ permutationIsEven f.orders.besideSecond

private theorem compiled_exchange {m p n out} (hit : compile? m p n = some out) : Exchanged out := by
  unfold compile? at hit
  obtain ⟨_,admitted,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨f,k⟩,skeleton,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,ties,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨a,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨b,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨first,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨second,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨u,hu,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨x,hx,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y,hy,hout⟩ := Option.bind_eq_some_iff.mp hit
  cases hout
  simp [guard] at admitted ties
  have arms := skeleton_arms admitted.2.2.2.2.2 skeleton
  have nd := (aux_physical hu).2.1
  have result := at_site nd ties.2 arms hx hy
  exact ⟨result.2,result.1.2⟩

theorem raw_exchange {m i j f} (hit : RingCyclicOxime.frame? m i j = some f) :
    AdjacentExchange f.orders.besideFirst f.orders.besideSecond ∧
    permutationIsEven f.orders.besideFirst ≠ permutationIsEven f.orders.besideSecond := by
  unfold RingCyclicOxime.frame? at hit
  split at hit <;> exact compiled_exchange hit

/-- Every successful graph-only oxime prediction gives the same coupling
on both OH faces, at every supported ring size and pendant depth. -/
theorem uniform_faces {m i j c} (hit : rawCoupling? m i j = some c) :
    c.besideFirst = c.besideSecond := by
  obtain ⟨f,hf,hc⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,odd⟩ := raw_exchange hf
  exact (face_independent hc).mpr odd

theorem universal_pair {m i j cfg report} (got : RingCyclicOxime.fromRaw? m cfg i j = some report) :
    ∃ same, rawCoupling? m i j = some ⟨same,same⟩ ∧
      ∀ g r, RingCyclicOxime.fromRaw? m g i j = some r → ((r.bond = .seqCis ↔ r.atom = .R) ↔ same = true) := by
  obtain ⟨_,_,⟨c,d⟩,_,_,h,_⟩ := raw_report got
  obtain rfl : c = d := uniform_faces h
  exact ⟨c,h,fun _ _ ok => all_geometries h ok⟩

/-- A proposed structural prediction now has only two ranking obligations:
the two auxiliary orders must disagree in parity, and the first auxiliary
and first final orders must have the proposed relative parity. -/
theorem prediction_iff {m i j f} (hit : RingCyclicOxime.frame? m i j = some f) (same : Bool) :
    rawCoupling? m i j = some ⟨same,same⟩ ↔
      permutationIsEven f.orders.firstAux ≠ permutationIsEven f.orders.secondAux ∧
      (permutationIsEven f.orders.firstAux == permutationIsEven f.orders.besideFirst) = same := by
  have odd := (raw_exchange hit).2
  simp only [rawCoupling?,hit,Option.bind_some,coupling?]
  revert odd
  cases permutationIsEven f.orders.firstAux <;> cases permutationIsEven f.orders.secondAux <;>
    cases permutationIsEven f.orders.besideFirst <;> cases permutationIsEven f.orders.besideSecond <;>
    cases same <;> decide

/-- On one graph, two admitted geometries change the imine label exactly
when they change the opposite atom label. -/
theorem descriptors_change_together {m i j g h left right}
    (one : RingCyclicOxime.fromRaw? m g i j = some left)
    (two : RingCyclicOxime.fromRaw? m h i j = some right) :
    left.bond ≠ right.bond ↔ left.atom ≠ right.atom := by
  obtain ⟨same,_,all⟩ := universal_pair one
  have l := all _ _ one
  have r := all _ _ two
  revert l r
  cases left.bond <;> cases right.bond <;> cases left.atom <;> cases right.atom <;> cases same <;> decide

end CyclicOximeFaceExchange
assert_kernel_only CyclicOximeFaceExchange.raw_exchange
assert_kernel_only CyclicOximeFaceExchange.uniform_faces
assert_kernel_only CyclicOximeFaceExchange.universal_pair
assert_kernel_only CyclicOximeFaceExchange.single_tie_exchange
assert_kernel_only CyclicOximeFaceExchange.prediction_iff
assert_kernel_only CyclicOximeFaceExchange.descriptors_change_together

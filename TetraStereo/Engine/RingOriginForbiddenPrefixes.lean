import TetraStereo.Engine.RingClosureOriginBisector
import TetraStereo.Engine.RingOriginOrderCheck

/-! Compile the entire origin-order domain of a construction root into forbidden
address prefixes. Only neighbours in construction-depth order generate cuts. -/
namespace TetraStereo.Engine.RingOriginForbiddenPrefixes
open OneCenter CanonicalComparisonFrame RingClosureOriginBisector
abbrev Address := List Nat

/-- Nonempty boundaries are precisely the prefix tests whose truth can change
when moving from the empty reference address to a focus. -/
private def boundaryList (c : Cut) := c.boundary.toList.filter (fun p => !p.isEmpty)

def Allows (bs : List Address) (f : Address) := ∀ b ∈ bs, ¬ b <+: f

private theorem same_bit (c : Cut) (f : Address) :
    Allows (boundaryList c) f ↔ c.wins f = c.wins [] := by
  cases c with
  | mk p flag =>
    cases p with
    | none => simp [Allows,boundaryList,Cut.wins]
    | some p =>
      cases p with
      | nil => simp [Allows,boundaryList,Cut.wins]
      | cons x xs => cases flag <;> simp [Allows,boundaryList,Cut.wins]

private def pair (a b : Address) := boundaryList (cut a b) ++ boundaryList (cut b a)

private def Agrees (f a b : Address) : Prop :=
  (a.length < b.length ↔ pathDistance f a < pathDistance f b) ∧
  (b.length < a.length ↔ pathDistance f b < pathDistance f a)

private theorem pair_exact (f a b : Address) : Allows (pair a b) f ↔ Agrees f a b := by
  have bit (x y : Address) : Allows (boundaryList (cut x y)) f ↔
      (x.length < y.length ↔ pathDistance f x < pathDistance f y) := by
    rw [same_bit]
    have z := cut_exact [] x y
    simp [pathDistance,commonPrefixLength] at z
    have h := cut_exact f x y
    cases hz : (cut x y).wins [] <;> cases hf : (cut x y).wins f <;> simp_all
    omega
  change (∀ x ∈ _ ++ _, ¬ x <+: f) ↔ _
  simpa only [List.forall_mem_append,Agrees] using and_congr (bit a b) (bit b a)

private def edges : List Address → List Address
  | a :: b :: xs => pair a b ++ edges (b :: xs)
  | _ => []

private def Step (f a b : Address) := a.length ≤ b.length ∧ Agrees f a b

private instance (f : Address) : IsTrans Address (Step f) where
  trans := by
    intro a b c ab bc
    rcases ab with ⟨_,_,_⟩
    rcases bc with ⟨_,_,_⟩
    unfold Step Agrees
    omega

private theorem edges_chain (f : Address) (ps : List Address)
    (sorted : ps.Pairwise (fun a b => a.length ≤ b.length)) :
    Allows (edges ps) f ↔ ps.IsChain (Step f) := by
  match ps with
  | [] | [_] => simp [edges,Allows]
  | a :: b :: xs =>
    obtain ⟨pre,tail⟩ := List.pairwise_cons.mp sorted
    have h := pre b List.mem_cons_self
    simp only [edges,Allows,List.forall_mem_append,List.isChain_cons_cons]
    exact and_congr ((pair_exact f a b).trans (by simp [Step,h])) (edges_chain f _ tail)

private def sorted (ps : List Address) := ps.mergeSort (fun a b => a.length ≤ b.length)

private theorem ordered (ps : List Address) :
    (sorted ps).Pairwise (fun a b => a.length ≤ b.length) := by
  simpa [sorted] using (List.pairwise_mergeSort (le := fun (a b : Address) => decide (a.length ≤ b.length))
    (by simp; omega) (by simp; omega) ps)

/-- Remove a boundary if a strictly shorter forbidden prefix already covers it. -/
def minimal (bs : List Address) :=
  bs.dedup.filter fun p => !(bs.any fun q => decide (q <+: p ∧ q.length < p.length))

private theorem mem_minimal {bs : List Address} {a : Address} :
    a ∈ minimal bs ↔ a ∈ bs ∧ ∀ b ∈ bs, b <+: a → a.length ≤ b.length := by
  simp [minimal,not_and]

private theorem covers (bs : List Address) (a : Address) (ha : a ∈ bs) :
    ∃ b ∈ minimal bs, b <+: a := by
  by_cases ok : a ∈ minimal bs
  · exact ⟨a,ok,List.prefix_refl _⟩
  · simp only [mem_minimal,ha,true_and] at ok
    push_neg at ok
    obtain ⟨b,hb,pre,lt⟩ := ok
    obtain ⟨c,hc,small⟩ := covers bs b hb
    exact ⟨c,hc,small.trans pre⟩
termination_by a.length

theorem minimal_exact (bs : List Address) (f : Address) : Allows (minimal bs) f ↔ Allows bs f := by
  constructor
  · intro ok a ha pre
    obtain ⟨b,hb,small⟩ := covers bs a ha
    exact ok b hb (small.trans pre)
  · intro ok a ha
    exact ok a (mem_minimal.mp ha).1

/-- Every exact forbidden-prefix representation must contain each minimal
boundary, even if it can also contain redundant descendants. -/
theorem necessary {bs ts : List Address} (same : ∀ f, Allows bs f ↔ Allows ts f)
    {a : Address} (ha : a ∈ minimal bs) : a ∈ ts := by
  have bad : ¬ Allows ts a := fun ok => (same a).mpr ok a (mem_minimal.mp ha).1 (List.prefix_refl _)
  simp only [Allows,not_forall,not_not] at bad
  obtain ⟨t,ht,pre⟩ := bad
  have fail : ¬ Allows bs t := fun ok => (same t).mp ok t ht (List.prefix_refl _)
  simp only [Allows,not_forall,not_not] at fail
  obtain ⟨b,hb,small⟩ := fail
  have len := (mem_minimal.mp ha).2 b hb (small.trans pre)
  rwa [pre.eq_of_length_le (len.trans small.length_le)] at ht

def forbidden (ps : List Address) := minimal (edges (sorted ps))

theorem exact_domain (ps : List Address) (f : Address) :
    Allows (forbidden ps) f ↔ ∀ a ∈ ps, ∀ b ∈ ps,
      (a.length < b.length ↔ pathDistance f a < pathDistance f b) := by
  have mem (a : Address) : a ∈ sorted ps ↔ a ∈ ps := (List.mergeSort_perm ps _).mem_iff
  have ord := ordered ps
  have start : Allows (forbidden ps) f ↔ (sorted ps).Pairwise (Step f) := by
    rw [forbidden,minimal_exact]
    exact
      (edges_chain f (sorted ps) ord).trans List.isChain_iff_pairwise
  rw [start]
  constructor
  · intro h
    have both := List.Pairwise.forall_of_forall (R := Agrees f)
      (by intro a b p; exact ⟨p.2,p.1⟩) (by simp [Agrees])
      (h.imp fun p => p.2)
    intro a ha b hb
    exact (both ((mem a).mpr ha) ((mem b).mpr hb)).1
  · intro h
    exact ord.imp_of_mem fun ha hb le => ⟨le,h _ ((mem _).mp ha) _ ((mem _).mp hb),
      h _ ((mem _).mp hb) _ ((mem _).mp ha)⟩

private theorem boundary_size (c : Cut) : (boundaryList c).length ≤ 1 := by
  apply (List.length_filter_le ..).trans
  cases c.boundary <;> simp

private theorem edges_size (ps : List Address) : (edges ps).length ≤ 2*(ps.length-1) := by
  match ps with
  | [] | [_] => simp [edges]
  | a :: b :: xs =>
    have x := boundary_size (cut a b)
    have y := boundary_size (cut b a)
    have z := edges_size (b :: xs)
    simp only [List.length_cons] at z
    simp only [edges,pair,List.length_append,List.length_cons]
    omega

theorem size_bound (ps : List Address) : (forbidden ps).length ≤ 2*(ps.length-1) := by
  apply (List.length_filter_le ..).trans
  apply (List.dedup_sublist _).length_le.trans
  simpa [sorted] using edges_size (sorted ps)

/-- Any eligible focus below a forbidden prefix fails the entire pair-order
test. A particular descriptor can still be insensitive to that failure. -/
theorem ancestral {bs : List Address} {f g : Address} (pre : f <+: g)
    (safe : Allows bs g) : Allows bs f := fun b mem bad => safe b mem (bad.trans pre)

open private bounds from TetraStereo.Engine.RingClosureOriginBisector
open LocalizedChemicalRing (Input)
open RingActivePairs (Arm Site)
open RingOriginOrderDomain (Closure distance PreservesOrder Qualifies)

private def siteAddress {i : Input} (q : Site i) := q.val.node.history.reverse.map Fin.val

private def originAddress {i : Input} (q : Site i) (d : Nat) :=
  (RingSingleCycleOrigin.originPath q.val.node d).map Fin.val

private def readOrigin? {i : Input} (r : i.certified.Atom) (q : Site i) : Option Address :=
  if q.val.root = r then
    match q.val.node.provenance with
    | .ringDuplicate d => some (originAddress q d)
    | _ => none
  else none

def origins (i : Input) (r : i.certified.Atom) :=
  ((RingActiveDistanceSchedule.sites i).filterMap (readOrigin? r)).dedup

private theorem mem_origins {i : Input} {f : Site i} {a : Address} :
    a ∈ origins i f.val.root ↔ ∃ (q : Arm i) (d : Nat), Closure f q d ∧ originAddress q.occurrence d = a := by
  simp only [origins,List.mem_dedup,List.mem_filterMap]
  constructor
  · rintro ⟨q,_,found⟩
    unfold readOrigin? at found
    split at found
    · rename_i root
      cases h : q.val.node.provenance <;> simp [h] at found
      case ringDuplicate d => exact ⟨⟨q,none⟩,d,⟨root,h⟩,found⟩
    · contradiction
  · rintro ⟨q,d,c,rfl⟩
    exact ⟨q.occurrence,List.mem_attach ..,by simp [readOrigin?,c.1,c.2]⟩

private theorem depth {i : Input} {f : Site i} {q : Arm i} {d} (c : Closure f q d) :
    (originAddress q.occurrence d).length = d+1 := by
  obtain ⟨_,_,_,_,len⟩ := RingOriginSeparation.origin_real q.occurrence c.2
  simpa [originAddress] using len

private theorem shared_fin {n : Nat} (a b : List (Fin n)) :
    commonPrefixLength (a.map Fin.val) (b.map Fin.val) = RingSingleCycleOrigin.shared a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b =>
      by_cases h : x = y
      · subst y; simp [commonPrefixLength,RingSingleCycleOrigin.shared,ih]
      · have ne : x.val ≠ y.val := fun e => h (Fin.ext e)
        simp [commonPrefixLength,RingSingleCycleOrigin.shared,ne,h]

private theorem distance_fin {n : Nat} (a b : List (Fin n)) :
    pathDistance (a.map Fin.val) (b.map Fin.val) = RingSingleCycleOrigin.pathDistance a b := by
  have h := bounds (a.map Fin.val) (b.map Fin.val)
  simp only [List.length_map,shared_fin] at h
  simp only [pathDistance,RingSingleCycleOrigin.pathDistance,List.length_map,shared_fin]
  omega

private theorem metric {i : Input} (f : Site i) (q : Arm i) (d : Nat) :
    pathDistance (siteAddress f) (originAddress q.occurrence d) = distance f q d :=
  distance_fin _ _

/-- The compiled forbidden-prefix test is equivalent to all pairwise closure
comparisons on the native public single-bond ring schedule, including ties. -/
theorem scheduled {i : Input} (f : Site i) :
    Allows (forbidden (origins i f.val.root)) (siteAddress f) ↔ PreservesOrder f := by
  rw [exact_domain]
  constructor
  · intro ok q p d e cq cp
    have h := ok (originAddress q.occurrence d) ((mem_origins (f := f)).mpr ⟨q,d,cq,rfl⟩)
      (originAddress p.occurrence e) ((mem_origins (f := f)).mpr ⟨p,e,cp,rfl⟩)
    simpa only [depth cq,depth cp,metric,Nat.add_lt_add_iff_right] using h
  · intro ok a ha b hb
    obtain ⟨q,d,cq,rfl⟩ := (mem_origins (f := f)).mp ha
    obtain ⟨p,e,cp,rfl⟩ := (mem_origins (f := f)).mp hb
    simpa only [depth cq,depth cp,metric,Nat.add_lt_add_iff_right] using ok q p d e cq cp

/-- Compute the prefix table once per construction root. -/
def check (i : Input) (r : i.certified.Atom) : Bool :=
  let bs := forbidden (origins i r)
  (RingActiveDistanceSchedule.sites i).all fun f =>
    if RingEligibleGraph.candidate (RingPyramidalPublication.eligible i) r f then
      bs.all fun b => !decide (b <+: siteAddress f)
    else true

theorem check_iff (i : Input) (r : i.certified.Atom) : check i r = true ↔ Qualifies i r := by
  simp only [check,List.all_eq_true]
  constructor
  · intro h f cand
    apply (scheduled f).mp
    have row := h f (List.mem_attach ..)
    simpa [cand,cand.1,Allows] using row
  · intro h f _
    split_ifs with cand
    · have ok := (scheduled f).mpr (h f cand)
      simpa [Allows,cand.1] using ok
    · rfl

theorem raw_exact (m : RawMolecule) (g : SpatialConfiguration) (ids : List Nat)
    (ok : ∀ i atoms, RingRawComparisonLift.RawTrace m g ids i atoms → ∀ r ∈ atoms, check i r = true) :
    RingOriginMetricReport.fromRaw? m g ids = RingHydrogenReport.fromRaw? m g ids :=
  RingOriginOrderDomain.raw_exact m g ids fun i atoms trace r hr =>
    (check_iff i r).mp (ok i atoms trace r hr)

end TetraStereo.Engine.RingOriginForbiddenPrefixes
assert_kernel_only TetraStereo.Engine.RingOriginForbiddenPrefixes.exact_domain
assert_kernel_only TetraStereo.Engine.RingOriginForbiddenPrefixes.ancestral
assert_kernel_only TetraStereo.Engine.RingOriginForbiddenPrefixes.size_bound
assert_kernel_only TetraStereo.Engine.RingOriginForbiddenPrefixes.necessary
assert_kernel_only TetraStereo.Engine.RingOriginForbiddenPrefixes.scheduled
assert_kernel_only TetraStereo.Engine.RingOriginForbiddenPrefixes.check_iff
assert_kernel_only TetraStereo.Engine.RingOriginForbiddenPrefixes.raw_exact

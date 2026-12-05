import TetraStereo.Engine.RingAuxiliaryClosureChoice

/-! Classify every focus for a fixed pair of represented duplicate origins in
the occurrence tree. Addresses here start at the construction root. -/
namespace TetraStereo.Engine.RingClosureOriginBisector
open OneCenter RawMolecule CanonicalComparisonFrame
open RingAuxiliaryClosureChoice (distance? origin? bondOrigin?)

private theorem bounds (f a : List Nat) : commonPrefixLength f a ≤ f.length ∧
    commonPrefixLength f a ≤ a.length := by
  induction f generalizing a with
  | nil => simp [commonPrefixLength]
  | cons x f ih =>
    cases a with
    | nil => simp [commonPrefixLength]
    | cons y a =>
      have := ih a
      by_cases h : x = y
      · simp [commonPrefixLength,h]; omega
      · simp [commonPrefixLength,h]

private theorem tripod (f a b : List Nat) :
    let x := commonPrefixLength f a
    let y := commonPrefixLength f b
    let k := commonPrefixLength a b
    (x = y ∧ x ≤ k) ∨ (x = k ∧ k < y) ∨ (y = k ∧ k < x) := by
  induction f generalizing a b with
  | nil => simp [commonPrefixLength]
  | cons u f ih =>
    cases a with
    | nil => simp [commonPrefixLength]; omega
    | cons v a =>
      cases b with
      | nil => by_cases uv : u = v <;> simp [commonPrefixLength,uv]
      | cons w b =>
        have H := ih a b
        dsimp only at H
        by_cases uv : u = v
        · subst v
          by_cases uw : u = w
          · subst w
            simp only [commonPrefixLength,ite_true]
            omega
          · simp [commonPrefixLength,uw]
        · by_cases uw : u = w
          · subst w
            simp [commonPrefixLength,uv,Ne.symm uv]
          · by_cases vw : v = w <;> simp [commonPrefixLength,uv,uw,vw]

private theorem prefix_test (f a : List Nat) (n : Nat) :
    n ≤ commonPrefixLength f a ↔ n ≤ a.length ∧ a.take n <+: f := by
  induction n generalizing a f with
  | zero => simp
  | succ n ih =>
    cases a with
    | nil => cases f <;> simp [commonPrefixLength]
    | cons x a =>
      cases f with
      | nil => simp [commonPrefixLength]
      | cons y f =>
        by_cases h : y = x
        · subst y
          simpa [commonPrefixLength,Nat.one_add] using ih f a
        · simp [commonPrefixLength,h,Ne.symm h]

/-- Membership in one descendant subtree, or its complement. An absent
boundary represents an empty subtree. -/
structure Cut where
  boundary : Option (List Nat)
  insideWins : Bool
  deriving Repr

def Cut.wins (c : Cut) (f : List Nat) : Bool :=
  (c.boundary.any fun p => decide (p <+: f)) == c.insideWins

private def boundary (a : List Nat) (n : Nat) : Option (List Nat) :=
  if n ≤ a.length then some (a.take n) else none

private theorem inside_boundary (f a : List Nat) (n : Nat) :
    ((boundary a n).any fun p => decide (p <+: f)) = decide (n ≤ commonPrefixLength f a) := by
  by_cases ok : n ≤ a.length <;> simp [boundary,ok,prefix_test]

/-- Compile the strict comparison "a is nearer than b" into one prefix test. -/
def cut (a b : List Nat) : Cut :=
  let k := commonPrefixLength a b
  if b.length ≤ a.length then
    ⟨boundary a (k + (a.length - b.length) / 2 + 1),true⟩
  else
    ⟨boundary b (k + (b.length - a.length + 1) / 2),false⟩

theorem cut_exact (f a b : List Nat) :
    (cut a b).wins f = true ↔ pathDistance f a < pathDistance f b := by
  have tri := tripod f a b
  dsimp only at tri
  have ba := bounds f a
  have bb := bounds f b
  unfold cut
  split <;> simp only [Cut.wins,inside_boundary,beq_true,beq_false,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not,pathDistance] <;> omega

/-- One representative for each realized vector of comparisons suffices.
A longest matching boundary has exactly the same prefix tests as the focus. -/
def representatives (cuts : List Cut) : List (List Nat) := [] :: cuts.filterMap Cut.boundary

private theorem longest (f : List Nat) (ps : List (List Nat)) :
    ∃ q ∈ ([] :: ps), q <+: f ∧ ∀ p ∈ ps, p <+: f → p.length ≤ q.length := by
  induction ps with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨q,hq,pref,maximal⟩ := ih
    by_cases deeper : p <+: f ∧ q.length < p.length
    · exact ⟨p,by simp,deeper.1,by
        intro r hr pre
        rcases List.mem_cons.mp hr with rfl | mem
        · exact Nat.le_refl _
        · exact (maximal r mem pre).trans deeper.2.le⟩
    · refine ⟨q,by simpa only [List.mem_cons] using (show q = [] ∨ q = p ∨ q ∈ ps from
          (List.mem_cons.mp hq).imp_right Or.inr),pref,?_⟩
      intro r hr pre
      rcases List.mem_cons.mp hr with rfl | mem
      · exact Nat.le_of_not_gt (fun h => deeper ⟨pre,h⟩)
      · exact maximal r mem pre

theorem representatives_exact (cuts : List Cut) (f : List Nat) :
    ∃ q ∈ representatives cuts, q <+: f ∧ ∀ c ∈ cuts, c.wins q = c.wins f := by
  obtain ⟨q,mem,pre,maximal⟩ := longest f (cuts.filterMap Cut.boundary)
  refine ⟨q,mem,pre,?_⟩
  intro c hc
  cases h : c.boundary with
  | none => simp [Cut.wins,h]
  | some p =>
    have same : p <+: q ↔ p <+: f :=
      ⟨fun hp => hp.trans pre, fun hp => List.prefix_of_prefix_length_le hp pre
        (maximal p (List.mem_filterMap.mpr ⟨c,hc,h⟩) hp)⟩
    simp [Cut.wins,h,same]

/-- All binary priority patterns obtainable from one focus, including the
joint false/false pattern for an equidistant pair queried in both directions. -/
def patterns (cuts : List Cut) : List (List Bool) :=
  (representatives cuts).dedup.map fun f => cuts.map (·.wins f)

theorem mem_patterns {cuts : List Cut} {bits : List Bool} :
    bits ∈ patterns cuts ↔ ∃ f : List Nat, cuts.map (·.wins f) = bits := by
  simp only [patterns,List.mem_map,List.mem_dedup]
  constructor
  · rintro ⟨f,_,h⟩
    exact ⟨f,h⟩
  · rintro ⟨f,rfl⟩
    obtain ⟨q,hq,_,same⟩ := representatives_exact cuts f
    exact ⟨q,hq,List.map_congr_left same⟩

private theorem prefix_of_same_pattern {cuts : List Cut} {p q : List Nat}
    (hp : p ∈ representatives cuts) (same : cuts.map (·.wins p) = cuts.map (·.wins q)) :
    p <+: q := by
  rcases List.mem_cons.mp hp with rfl | mem
  · simp
  obtain ⟨c,hc,bound⟩ := List.mem_filterMap.mp mem
  have agree := List.map_inj_left.mp same c hc
  by_contra missing
  cases flag : c.insideWins <;> simp [Cut.wins,bound,flag,missing] at agree

/-- Different boundary addresses realize different patterns. Together with
completeness this gives the exact count from the boundary addresses alone. -/
theorem patterns_nodup (cuts : List Cut) : (patterns cuts).Nodup := by
  apply List.Nodup.map_on _ (List.nodup_dedup _)
  intro p hp q hq same
  have left := prefix_of_same_pattern (List.mem_dedup.mp hp) same
  have right := prefix_of_same_pattern (List.mem_dedup.mp hq) same.symm
  exact left.eq_of_length_le right.length_le

theorem pattern_count (cuts : List Cut) :
    (patterns cuts).length = (representatives cuts).dedup.length := List.length_map _

/-- Even on arbitrarily deep trees, m strict comparisons at a single focus
realize at most m+1 different joint results. -/
theorem pattern_bound (cuts : List Cut) : (patterns cuts).length ≤ cuts.length + 1 := by
  rw [pattern_count]
  apply (List.dedup_sublist _).length_le.trans
  exact Nat.add_le_add_right (List.length_filterMap_le Cut.boundary cuts) 1

/-- Resolve the actual occurrence for either kind of duplicate on the fixed view. -/
def represented? (v : CanonicalSourceTree) (n : CanonicalBranchNode) : Option CanonicalBranchNode :=
  match n.provenance with
  | .ringDuplicate d => origin? v n d
  | .multipleBondDuplicate _ => bondOrigin? v n
  | _ => none

private theorem auxiliary_distance {v n o} (found : represented? v n = some o)
    (f : List Nat) (depth : Nat) :
    distance? .auxiliary v f depth n = some (frameDistance f o.history) := by
  cases tag : n.provenance <;> simp [represented?,tag] at found <;> simp [distance?,tag,found]

def pairCut? (v : CanonicalSourceTree) (a b : CanonicalBranchNode) : Option Cut := do
  let x ← represented? v a
  let y ← represented? v b
  return cut x.history.reverse y.history.reverse

/-- The prefix decision is the native Rule 1b distance comparison at every
focus. The two duplicates may come from different kinds of closure. -/
theorem pairCut_exact {v a b c} (ok : pairCut? v a b = some c)
    (f : List Nat) (da db : Nat) :
    c.wins f.reverse = true ↔ ∃ x y, distance? .auxiliary v f da a = some x ∧
      distance? .auxiliary v f db b = some y ∧ x < y := by
  obtain ⟨x,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,hy,out⟩ := Option.bind_eq_some_iff.mp ok
  cases out
  rw [cut_exact,auxiliary_distance hx,auxiliary_distance hy]
  simp [frameDistance]

end TetraStereo.Engine.RingClosureOriginBisector
assert_kernel_only TetraStereo.Engine.RingClosureOriginBisector.cut_exact
assert_kernel_only TetraStereo.Engine.RingClosureOriginBisector.representatives_exact
assert_kernel_only TetraStereo.Engine.RingClosureOriginBisector.mem_patterns
assert_kernel_only TetraStereo.Engine.RingClosureOriginBisector.pairCut_exact
assert_kernel_only TetraStereo.Engine.RingClosureOriginBisector.pattern_bound
assert_kernel_only TetraStereo.Engine.RingClosureOriginBisector.patterns_nodup
assert_kernel_only TetraStereo.Engine.RingClosureOriginBisector.pattern_count

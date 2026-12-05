import TetraStereo.Engine.RingDonorCentroid

/-! Locate every possible incoming Rule 1a tie on an arbitrary fixed occurrence tree. -/
namespace TetraStereo.Engine.RingRootwardTieSearch
open OneCenter RawMolecule RingDonorCentroid RingCoreDirection
open private children cut component? EdgeReader from TetraStereo.Engine.RingAlkeneAuxiliary
open private balance child_lt small_below tied_counts from TetraStereo.Engine.RingDonorCentroid
open private toList_mass ofList_mass from TetraStereo.Engine.RingCoreDirection

def incoming (c : Cursor) := (c.back.toList.map nodes).sum

/-- Equal occurrence counts are necessary for two completed Rule 1a columns to tie. -/
def candidate (c : Cursor) := (children c.tree).any fun v => nodes v == incoming c

private theorem size_eq (c : Cursor) : c.total = incoming c + nodes c.tree := rfl

private theorem enter_size (c : Cursor) (mem : u ∈ children c.tree) :
    incoming (c.enter u) + nodes u = c.total := by
  simpa [incoming,Cursor.enter] using balance c mem

private theorem enter_total (c : Cursor) (mem : u ∈ children c.tree) : (c.enter u).total = c.total := by
  change incoming (c.enter u) + nodes u = c.total
  exact enter_size c mem

private theorem other_size (c : Cursor) (hv : v ∈ children c.tree)
    (diff : v ≠ u) : incoming c + nodes v + 1 ≤ incoming (c.enter u) := by
  have rest : v ∈ (children c.tree).erase u := (List.mem_erase_of_ne diff).mpr hv
  have le := List.single_le_sum (fun _ _ => Nat.zero_le _) (nodes v)
    (List.mem_map.mpr ⟨v,rest,rfl⟩ : nodes v ∈ (((children c.tree).erase u).map nodes))
  simp [incoming,Cursor.enter,cut,nodes,ofList_mass,List.map_append,List.sum_append]
  omega

private def next? (c : Cursor) := (children c.tree).find? (fun u => 2 * nodes u > c.total)

private theorem next_large (h : next? c = some u) : c.total < 2 * nodes u :=
  of_decide_eq_true (List.find?_some (p := fun v => decide (2 * nodes v > c.total)) h)

private theorem next_of_large (c : Cursor) (hu : u ∈ children c.tree) (big : c.total < 2 * nodes u) :
    next? c = some u := by
  cases h : next? c with
  | none =>
    have small := List.find?_eq_none.mp h u hu
    simp [big] at small
  | some v =>
    have hv := List.mem_of_find?_eq_some h
    have bv := next_large h
    by_contra diff
    have ne : u ≠ v := by simpa [eq_comm] using diff
    have le := other_size c hu ne
    have eqn := enter_size c hv
    omega

/-- Test only on the path from the construction root toward a centroid.
Returns each cursor having an outward component equal in size to the incoming one. -/
def scan : Nat → Cursor → List Cursor
  | 0,_ => []
  | k+1,c =>
    (if candidate c then [c] else []) ++
      match next? c with
      | none => [] | some u => scan k (c.enter u)

private theorem heavy_required {c d : Cursor} (hu : u ∈ children c.tree) (walk : Reach (c.enter u) d)
    (ok : candidate d = true) : c.total < 2 * nodes u := by
  by_contra miss
  have size := enter_size c hu
  have small : nodes u ≤ nodes (cut c.tree u c.back) := by
    simpa [incoming,Cursor.enter] using (show nodes u ≤ incoming (c.enter u) by omega)
  obtain ⟨b,hb,le⟩ := small_below walk rfl small
  obtain ⟨v,hv,eqn⟩ := List.any_eq_true.mp ok
  have eqv : nodes v = nodes b := by simpa [incoming,hb] using eqn
  have lt := child_lt d hv
  omega

theorem scan_exact {k c d} (fuel : nodes c.tree ≤ k) :
    d ∈ scan k c ↔ Reach c d ∧ candidate d = true := by
  induction k generalizing c with
  | zero => cases h : c.tree with | node n cs => simp [h,nodes] at fuel
  | succ k ih =>
    rw [scan,List.mem_append]
    constructor
    · rintro (here | later)
      · split at here
        · rename_i ok
          obtain rfl : d = c := by simpa using here
          exact ⟨.here,ok⟩
        · contradiction
      · cases h : next? c with
        | none => simp [h] at later
        | some u =>
          have hu := List.mem_of_find?_eq_some h
          have lt := child_lt c hu
          obtain ⟨walk,ok⟩ := (ih (c := c.enter u) (by change nodes u ≤ k; omega)).mp
            (by simpa [h] using later)
          exact ⟨.step hu walk,ok⟩
    · rintro ⟨walk,ok⟩
      cases walk with
      | here => simp [ok]
      | step hu walk =>
        have h := next_of_large c hu (heavy_required hu walk ok)
        have lt := child_lt c hu
        exact Or.inr (by rw [h]; exact (ih (c := c.enter _) (Nat.le_of_lt_succ (lt_of_lt_of_le lt fuel))).mpr ⟨walk,ok⟩)

/-- A doubling bound on the total number of candidates across the entire tree. -/
theorem scan_budget (k : Nat) (c : Cursor) :
    2 ^ (scan k c).length * (incoming c + 1) ≤ c.total + 1 := by
  induction k generalizing c with
  | zero => simp [scan,size_eq]
  | succ k ih =>
    cases h : next? c with
    | none =>
      cases ok : candidate c with
      | false => simp [scan,h,ok,size_eq]
      | true =>
        obtain ⟨v,hv,eqn⟩ := List.any_eq_true.mp ok
        have lt := child_lt c hv
        have eqv := beq_iff_eq.mp eqn
        simp [scan,h,ok,size_eq]
        omega
    | some u =>
      have hu := List.mem_of_find?_eq_some h
      have bound := ih (c.enter u)
      rw [enter_total c hu] at bound
      have size := enter_size c hu
      have lt := child_lt c hu
      have total := size_eq c
      cases ok : candidate c with
      | false =>
        simp [scan,h,ok]
        exact le_trans (Nat.mul_le_mul_left _ (by omega)) bound
      | true =>
        obtain ⟨v,hv,eqn⟩ := List.any_eq_true.mp ok
        have eqv := beq_iff_eq.mp eqn
        have big := next_large h
        have ne : v ≠ u := by rintro rfl; omega
        have le := other_size c hv ne
        simp [scan,h,ok,pow_succ,Nat.mul_assoc]
        exact le_trans (Nat.mul_le_mul_left _ (by omega)) bound

/-- Includes a native constitutional tie for any supported component reader and metric. -/
theorem compiled_tie_mem {c d : Cursor} (walk : Reach c d) (back : d.back = some b)
    (hv : v ∈ children d.tree) (m : RawMolecule) (dist : Nat → CanonicalBranchNode → Option Nat)
    (edge : EdgeReader) (fuel depth : Nat) (context : CanonicalSourceTree)
    (obs : Option CanonicalRule3Observation)
    (left : component? m dist edge fuel depth context b obs = some a)
    (right : component? m dist edge fuel depth context v obs = some z)
    (tie : tied a.constitutional z.constitutional) : d ∈ scan (nodes c.tree) c := by
  apply (scan_exact (Nat.le_refl _)).mpr
  refine ⟨walk,List.any_eq_true.mpr ⟨v,hv,?_⟩⟩
  have eqn := tied_counts tie
  rw [component_count _ _ _ _ _ _ _ _ _ left,component_count _ _ _ _ _ _ _ _ _ right] at eqn
  simp [incoming,back,eqn]

private theorem nodes_pos (t : CanonicalSourceTree) : 0 < nodes t := by
  cases t; simp [nodes]

/-- At the construction root the incoming component is empty. Even the first
candidate has at least one node behind it. -/
theorem root_budget (t : CanonicalSourceTree) :
    2 ^ ((scan (nodes t) ⟨t,none⟩).length + 1) ≤ nodes t + 1 := by
  let c : Cursor := ⟨t,none⟩
  have pos := nodes_pos t
  have off : candidate c = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨v,_,eqn⟩ := List.any_eq_true.mp on
    have impossible : nodes v = 0 := by simpa [c,incoming] using eqn
    exact (nodes_pos v).ne' impossible
  change 2 ^ ((scan (nodes t) c).length + 1) ≤ nodes t + 1
  cases hn : nodes t with
  | zero => omega
  | succ k =>
    rw [scan,if_neg (by simp [off])]
    cases h : next? c with
    | none => simp
    | some u =>
      have hu := List.mem_of_find?_eq_some h
      have inc := enter_size c hu
      have eqn : c.total = nodes t := by simp [c,Cursor.total]
      have lt := child_lt c hu
      change nodes u < nodes t at lt
      have bound := scan_budget k (c.enter u)
      rw [enter_total c hu,eqn] at bound
      simp only [List.nil_append,pow_succ]
      exact le_trans (Nat.mul_le_mul_left _ (show 2 ≤ incoming (c.enter u) + 1 by omega)) (by simpa [hn] using bound)

/-- No candidate can affect a comparison through its containing root arm
when that arm has a distinct sibling with the same complete Rule 1a key.
The two component builds can use different readers. -/
theorem excludes_tied_arm {c d : Cursor} (hu : u ∈ children c.tree) (hv : v ∈ children c.tree)
    (distinct : u ≠ v) (walk : Reach (c.enter u) d)
    (m : RawMolecule) (dist₁ dist₂ : Nat → CanonicalBranchNode → Option Nat)
    (edge₁ edge₂ : EdgeReader) (f₁ f₂ dep₁ dep₂ : Nat) (ctx₁ ctx₂ : CanonicalSourceTree)
    (obs₁ obs₂ : Option CanonicalRule3Observation)
    (left : component? m dist₁ edge₁ f₁ dep₁ ctx₁ u obs₁ = some a)
    (right : component? m dist₂ edge₂ f₂ dep₂ ctx₂ v obs₂ = some z)
    (tie : tied a.constitutional z.constitutional) : candidate d = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have big := heavy_required hu walk ok
  have le := other_size c hv distinct.symm
  have total := enter_size c hu
  have eqn := tied_counts tie
  rw [component_count _ _ _ _ _ _ _ _ _ left,component_count _ _ _ _ _ _ _ _ _ right] at eqn
  omega

end TetraStereo.Engine.RingRootwardTieSearch
assert_kernel_only TetraStereo.Engine.RingRootwardTieSearch.scan_exact
assert_kernel_only TetraStereo.Engine.RingRootwardTieSearch.scan_budget
assert_kernel_only TetraStereo.Engine.RingRootwardTieSearch.compiled_tie_mem
assert_kernel_only TetraStereo.Engine.RingRootwardTieSearch.root_budget
assert_kernel_only TetraStereo.Engine.RingRootwardTieSearch.excludes_tied_arm

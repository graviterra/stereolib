import TetraStereo.Engine.RingMancudePositions

/-! A fixed vacancy forces each edge of an odd ring in cyclic order. -/
namespace OddMancudeVacancy
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine.RingMancudePositions

/-- Number the first ring edge after the vacancy 0. The last edge before
it is 2k. Interior carbons each have exactly one incident double bond. -/
def Placement (k : Nat) (edge : Nat → Bool) : Prop :=
  edge 0 = false ∧ edge (2*k) = false ∧ ∀ i < 2*k, edge (i+1) = !edge i

private theorem flip (i : Nat) : decide ((i+1)%2 = 1) = !decide (i%2 = 1) := by
  by_cases h : i%2 = 1 <;> simp [h] <;> omega

theorem placement_iff (k : Nat) (edge : Nat → Bool) :
    Placement k edge ↔ ∀ i ≤ 2*k, edge i = decide (i%2 = 1) := by
  constructor
  · intro ⟨first,_,next⟩ i
    induction i with
    | zero => simp [first]
    | succ i ih =>
      intro bound
      rw [next i (by omega),ih (by omega),flip]
  · intro all
    refine ⟨by simpa using all 0 (by omega),by simpa using all (2*k) le_rfl,?_⟩
    intro i bound
    rw [all _ (by omega),all _ (by omega),flip]

/-- Every site can be selected as the vacancy. For a fixed observed
carbon, exactly one of those choices contributes zero and all others
contribute carbon. The vertices may have arbitrary distinct IDs. -/
theorem total_labels (sites : List Nat) (nd : sites.Nodup) (a : Nat) (ha : a ∈ sites) :
    (sites.map (fun vacancy => if vacancy = a then 0 else 6)).sum = (oddLabel sites.length).numerator := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem ha
  have missing := List.nodup_append.mp nd
  have pre : a ∉ before := fun mem => missing.2.2 a mem a (by simp) rfl
  have post : a ∉ after := (List.nodup_cons.mp missing.2.1).1
  have constant (xs : List Nat) (skip : a ∉ xs) :
      (xs.map (fun v => if v = a then 0 else 6)).sum = 6 * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have split : a ≠ x ∧ a ∉ xs := by simpa using skip
      simp [Ne.symm split.1,ih split.2,Nat.mul_add,Nat.add_comm]
  simp [constant before pre,constant after post,oddLabel,Nat.mul_add]

/-- An all-carbon attachment presents two real carbons and its averaged
duplicate. Everything beyond this sphere may differ. -/
def attached (n : Nat) (deeper : TetraStereo.Engine.RingRationalLigand.Table) :=
  [([],6)] :: [([0],6),([1],6),([2],canonicalLabelValue (oddLabel n))] :: deeper

theorem increasing {n m : Nat} (pos : 0 < n) (lt : n < m) :
    canonicalLabelValue (oddLabel n) < canonicalLabelValue (oddLabel m) := by
  have hm : 0 < m := by omega
  simp only [canonicalLabelValue,oddLabel,CIPAtomicLabel.effectiveDenominator,
    max_eq_left (show 1 ≤ n by omega),max_eq_left (show 1 ≤ m by omega),Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one]
  rw [div_lt_div_iff₀ (by exact_mod_cast pos) (by exact_mod_cast hm)]
  have h : (n : ℚ) < m := by exact_mod_cast lt
  norm_num
  nlinarith

theorem senior_size {n m : Nat} (pos : 0 < n) (lt : n < m) (xs ys) :
    TetraStereo.Engine.RingAlkeneSphereAudit.scan (attached m xs) (attached n ys) = .first 1 true := by
  have h := increasing pos lt
  have win : compareRule1aValue (canonicalLabelValue (oddLabel m)) (canonicalLabelValue (oddLabel n)) = .gt := by
    simp [compareRule1aValue,compareOfLessAndEq,not_lt_of_gt h,ne_of_gt h]
  have same : compareRule1aValue 6 6 = .eq := by decide
  simp [attached,TetraStereo.Engine.RingAlkeneSphereAudit.scan,compareSparseCanonicalLayer,
    List.compareLex_cons_cons,compareSparseCanonicalEntry_samePath,same,win]
  rfl

/-- Only the first two observed rows of each real arm are needed to
certify its public comparison. All deeper branching is unrestricted. -/
theorem raw_size {g : RawMolecule} {history : List Nat} {a b n m : Nat}
    (pos : 0 < n) (lt : n < m)
    (left : (arm? g history a).map (List.take 2) = some (attached m []))
    (right : (arm? g history b).map (List.take 2) = some (attached n [])) :
    compareArms? g history a b = some (.first 1 true) := by
  change (do
    let x ← arm? g history a
    let y ← arm? g history b
    return TetraStereo.Engine.RingAlkeneSphereAudit.scan x y) = _
  cases hx : arm? g history a <;> simp [hx] at left
  cases hy : arm? g history b <;> simp [hy] at right
  rename_i x y
  have restore (k : Nat) (t : TetraStereo.Engine.RingRationalLigand.Table)
      (h : t.take 2 = attached k []) : t = attached k (t.drop 2) := by
    simpa [h,attached] using (List.take_append_drop 2 t).symm
  simp only [bind,Option.bind_some,pure]
  rw [restore _ _ left,restore _ _ right,senior_size pos lt]

end OddMancudeVacancy
assert_kernel_only OddMancudeVacancy.placement_iff
assert_kernel_only OddMancudeVacancy.total_labels
assert_kernel_only OddMancudeVacancy.senior_size
assert_kernel_only OddMancudeVacancy.raw_size

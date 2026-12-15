import TetraStereo.Combinatorics.UniversalAtlasDecision
import TetraStereo.Combinatorics.UniversalAtlasTightPolicy

/-!
# When partial distances already force every missing entry

Fill unspecified entries with zero for the pivot search only. Check
the entire base row and every row actually chosen by the search.
A vanished residual ends the scan. In the four-query presentation
the remaining requests all repeat the base row.

A pivot test uses one fixed-size rational template. The seed expression
has at most two nested rank-one reductions at any tested diagonal in
three dimensions. We charge the entire search traversal even on an
early match, and each observation presence test separately.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonCage.Runtime Universal.Flip.Fan

variable {I : Type}

def zeroFill (O : Observations I) (i j : I) : ℚ := (O i j).getD 0

private def present (xs : List I) (O : Observations I) (a : I) :=
  forAll xs fun j => unitOp (O a j).isSome

private def scan (xs : List I) (O : Observations I) (K : I → I → ℚ) : ℕ → Meter Bool
  | 0 => unitOp true
  | k+1 =>
    (first xs fun i => unitOp (decide (0 < K i i))).next fun a =>
      match a with
      | none => unitOp true
      | some i => (present xs O i).and (scan xs O (reduce K i) k)

private theorem scan_steps (xs : List I) (O : Observations I) (K : I → I → ℚ) (k : ℕ) :
    (scan xs O K k).steps ≤ k * (4*xs.length+4) + 1 := by
  induction k generalizing K with
  | zero => simp [scan,unitOp]
  | succ k ih =>
    rw [Nat.succ_mul]
    simp only [scan,Meter.next,first,unitOp,cells_const,loop]
    split
    · simp only; omega
    next a _ =>
      have bound := ih (reduce K a)
      simp only [Meter.and,Meter.both,present,forAll,unitOp,cells_const,loop]
      omega

private theorem scan_out (xs : List I) (O : Observations I) (K : I → I → ℚ) (k : ℕ) :
    (scan xs O K (k+1)).out =
      match pivot xs K with
      | none => true
      | some i => (present xs O i).out && (scan xs O (reduce K i) k).out := by
  rw [scan]
  change (match pivot xs K with
    | none => unitOp true
    | some i => (present xs O i).and (scan xs O (reduce K i) k)).out = _
  cases pivot xs K <;> rfl

private theorem scan_iff (xs : List I) (O : Observations I) (K : I → I → ℚ) (k : ℕ)
    (o : I) (base : (present xs O o).out = true) :
    (scan xs O K k).out = true ↔
      ∀ i < k, (present xs O (Adaptive.select xs o K i)).out = true := by
  induction k generalizing K with
  | zero => simp [scan,unitOp]
  | succ k ih =>
    rw [scan_out]
    cases step : pivot xs K with
    | none =>
      exact iff_of_true rfl (fun i _ => by cases i <;> simpa [Adaptive.select,step] using base)
    | some a =>
      simp only [Bool.and_eq_true,ih]
      constructor
      · rintro ⟨first,rest⟩ (_ | i) lt
        · simpa only [Adaptive.select,step,Option.getD_some] using first
        simpa only [Adaptive.select,step] using rest i (Nat.lt_of_succ_lt_succ lt)
      intro all
      constructor
      · simpa only [Adaptive.select,step,Option.getD_some] using all 0 (Nat.succ_pos k)
      intro i lt
      simpa only [Adaptive.select,step] using all (i+1) (Nat.succ_lt_succ lt)

variable {n : ℕ} (o : Fin n) (O : Observations (Fin n))

def availableM : Meter Bool :=
  (tipIndicesM n).next fun xs =>
    (present xs O o).and (scan xs O (seed (zeroFill O) o) 3)

theorem availableM_steps : (availableM o O).steps ≤ 15*n + 17 := by
  have bound := scan_steps (List.finRange n) O (seed (zeroFill O) o) 3
  simp only [availableM,Meter.next,tipIndicesM_steps,tipIndicesM_out,Meter.and,Meter.both,
    present,forAll,unitOp,cells_const,loop,List.length_finRange] at bound ⊢
  omega

theorem availableM_iff :
    (availableM o O).out = true ↔
      ∀ k < 4, ∀ j, (O (Adaptive.ask (List.finRange n) o (zeroFill O) k) j).isSome = true := by
  let xs := List.finRange n
  have row (i) : (present xs O i).out = true ↔ ∀ j, (O i j).isSome = true := by
    simp only [present,forAll,unitOp,List.all_eq_true,xs,List.mem_finRange,forall_const]
  simp only [availableM,Meter.next,tipIndicesM_out,Meter.and,Meter.both,Bool.and_eq_true]
  constructor
  · rintro ⟨base,ok⟩ (_ | k) lt
    · exact (row o).mp base
    exact (row _).mp ((scan_iff xs O _ 3 o base).mp ok k (Nat.lt_of_succ_lt_succ lt))
  intro all
  have base := (row o).mpr (all 0 (by decide))
  exact ⟨base,(scan_iff xs O _ 3 o base).mpr
    (fun k lt => (row _).mpr (all (k+1) (Nat.succ_lt_succ lt)))⟩

private theorem scan_preserves (xs : List I) (obs : Observations I) (k : ℕ)
    {K : I → I → ℚ} {G : I → I → ℝ}
    (ok : (scan xs obs K k).out = true)
    (diag : ∀ i, liftQ K i i = G i i)
    (rows : ∀ a, (present xs obs a).out = true → ∀ i, liftQ K a i = G a i) :
    recover xs (liftQ K) k = recover xs G k := by
  induction k generalizing K G with
  | zero => rfl
  | succ k ih =>
    have same : pivot xs G = pivot xs K := by
      rw [← pivot_cast xs K]
      simp only [pivot,diag]
    rw [scan_out] at ok
    cases step : pivot xs K with
    | none => simp only [recover,pivot_cast,same,step]
    | some a =>
      simp only [step,Bool.and_eq_true] at ok
      have piece (i j) : term (liftQ K) a i j = term G a i j := by
        simp only [term,rows a ok.1]
      have down (i j) (eq : liftQ K i j = G i j) :
          liftQ (reduce K a) i j = reduce G a i j := by
        rw [reduce_cast,reduce,reduce,eq,piece]
      have rest := ih (G := reduce G a) ok.2 (fun i => down i i (diag i))
        (fun b hb i => down b i (rows b hb i))
      rw [reduce_cast] at rest
      funext i j
      simp only [recover,pivot_cast,same,step,piece,rest]

variable {o O}

/-- No assumption of symmetry, completeness or consistency is needed on
the observed entries. Every real metric extension, if one exists, agrees
everywhere with the rational reconstruction. -/
theorem available_forces {D : Fin n → Fin n → ℝ} (ok : (availableM o O).out = true)
    (pose : MetricPose D) (h : ∀ i j d, O i j = some d → D i j = (d:ℝ)) :
    liftQ (rebuild (List.finRange n) o (zeroFill O)) = D := by
  let xs := List.finRange n
  have observed (i) (full : (present xs O i).out = true) (j) :
      liftQ (zeroFill O) i j = D i j := by
    simp only [present,forAll,unitOp,xs,List.all_eq_true,List.mem_finRange,forall_const] at full
    obtain ⟨d,eq⟩ := Option.isSome_iff_exists.mp (full j)
    simp only [liftQ,zeroFill,eq,Option.getD_some,h i j d eq]
  simp only [availableM,Meter.next,tipIndicesM_out,Meter.and,Meter.both,Bool.and_eq_true] at ok
  have base := observed o ok.1
  have matchSeed := scan_preserves xs O 3 (G := seed D o) ok.2
    (by intro i; simp only [seed_cast,seed,if_true,base])
    (by intro a ha i; simp only [seed_cast,seed,base,observed a ha])
  rw [seed_cast] at matchSeed
  rw [rebuild_cast]
  calc
    _ = rebuild xs o D := congrArg distances matchSeed
    _ = D := ((metric_iff_rebuild List.mem_finRange o).mp pose).2

assert_kernel_only available_forces
assert_kernel_only availableM_steps
assert_kernel_only availableM_iff

end TetraStereo.Combinatorics.UniversalStereo.Atlas

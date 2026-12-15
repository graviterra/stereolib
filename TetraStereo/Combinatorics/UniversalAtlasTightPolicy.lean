import TetraStereo.Combinatorics.UniversalAtlasTightRows
import TetraStereo.Combinatorics.UniversalAtlasFixed

/-!
# A matching upper bound for adaptive complete-row queries

The partial table starts at zero. Each query reads a single row of the
unknown table, at a label computed entirely from previously read rows.
If the residual vanishes early the policy pads with the base label.
The result agrees with reconstruction on the original table, even for
malformed inputs.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Adaptive

variable {I α : Type} [Field α] [LinearOrder α]

def select (xs : List I) (o : I) (K : I → I → α) : ℕ → I
  | 0 => (pivot xs K).getD o
  | k+1 => match pivot xs K with
    | some a => select xs o (reduce K a) k
    | none => o

private theorem select_agrees (xs : List I) (o : I) (K G : I → I → α) (k : ℕ)
    (diag : ∀ i, G i i = K i i)
    (rows : ∀ n < k, G (select xs o K n) = K (select xs o K n)) :
    select xs o G k = select xs o K k ∧ recover xs G k = recover xs K k := by
  induction k generalizing K G with
  | zero => simp only [select,pivot,diag,recover,and_self]
  | succ k ih =>
    have agree : pivot xs G = pivot xs K := by simp only [pivot,diag]
    cases step : pivot xs K with
    | none => simp only [select,recover,agree,step,and_self]
    | some a =>
      have row : G a = K a := by simpa [select,step] using rows 0 (Nat.succ_pos k)
      have piece (i j) : term G a i j = term K a i j := by simp only [term,row]
      have rest : ∀ n < k, reduce G a (select xs o (reduce K a) n) =
          reduce K a (select xs o (reduce K a) n) := by
        intro n hn
        have eq := rows (n+1) (Nat.succ_lt_succ hn)
        simp only [select,step] at eq
        funext j
        rw [reduce,reduce,eq,piece]
      have down (i) : reduce G a i i = reduce K a i i := by rw [reduce,reduce,diag,piece]
      obtain ⟨sel,out⟩ := ih (reduce K a) (reduce G a) down rest
      constructor
      · simp only [select,agree,step,sel]
      funext i j
      simp only [recover,agree,step,piece,out]

variable [DecidableEq I]

def ask (xs : List I) (o : I) (B : I → I → α) : ℕ → I
  | 0 => o
  | n+1 => select xs o (seed B o) n

theorem ask_agrees (xs : List I) (o : I) (B C : I → I → α) (k : ℕ)
    (rows : ∀ n < k+1, C (ask xs o B n) = B (ask xs o B n)) :
    ask xs o C (k+1) = ask xs o B (k+1) ∧
      recover xs (seed C o) k = recover xs (seed B o) k := by
  have base : C o = B o := rows 0 (Nat.succ_pos k)
  apply select_agrees
  · intro i
    simp [seed,base]
  intro n hn
  have eq := rows (n+1) (Nat.succ_lt_succ hn)
  rw [ask] at eq
  funext i
  simp only [seed,base,eq]

def sample (xs : List I) (o : I) (B : I → I → α) : ℕ → I → I → α
  | 0 => fun _ _ => 0
  | n+1 =>
    let C := sample xs o B n
    let i := ask xs o C n
    Function.update C i (B i)

theorem sample_agrees (xs : List I) (o : I) (B : I → I → α) (k : ℕ) :
    ∀ n < k, sample xs o B k (ask xs o B n) = B (ask xs o B n) := by
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    have label : ask xs o (sample xs o B k) k = ask xs o B k := by
      cases k with
      | zero => rfl
      | succ k => exact (ask_agrees xs o B _ k ih).1
    intro n hn
    simp only [sample,label]
    by_cases eq : ask xs o B n = ask xs o B k
    · rw [eq,Function.update_self]
    rw [Function.update_of_ne eq]
    apply ih
    have ne : n ≠ k := fun e => eq (congrArg (ask xs o B) e)
    omega

theorem four (xs : List I) (o : I) (B : I → I → α) :
    rebuild xs o (sample xs o B 4) = rebuild xs o B :=
  congrArg distances (ask_agrees xs o B _ 3 (sample_agrees xs o B 4)).2

abbrev Row (I : Type) := I → ℚ
abbrev Table (I : Type) := I → Row I

def policy (a : I) (b : Row I → I) (c : Row I → Row I → I)
    (d : Row I → Row I → Row I → I)
    (out : Row I → Row I → Row I → Row I → Table I) (B : Table I) : Table I :=
  let r := B a
  let s := B (b r)
  let t := B (c r s)
  out r s t (B (d r s t))

/-- A four-query decision tree whose output function sees only its
four answers. Its first label is arbitrary. -/
theorem strategy (xs : List I) (o : I) (full : ∀ i, i ∈ xs) :
    ∃ b c d out, ∀ B : Table I, MetricPose (liftQ B) → policy o b c d out B = B := by
  let first (r : Row I) := Function.update (fun _ _ => 0) o r
  let b r := ask xs o (first r) 1
  let second r s := Function.update (first r) (b r) s
  let c r s := ask xs o (second r s) 2
  let third r s t := Function.update (second r s) (c r s) t
  let d r s t := ask xs o (third r s t) 3
  let out r s t u := rebuild xs o (Function.update (third r s t) (d r s t) u)
  refine ⟨b,c,d,out,fun B pose => ?_⟩
  change rebuild xs o (sample xs o B 4) = B
  rw [four]
  apply liftQ_injective
  rw [rebuild_cast]
  exact ((metric_iff_rebuild full o).mp pose).2

/-- On the same five-site domain the deterministic worst-case row
complexity is exactly four. -/
theorem sharp (o : Tight.Label) :
    (∃ b c d out, ∀ B : Tight.Table, MetricPose (liftQ B) → policy o b c d out B = B) ∧
    (∀ a b c out, ¬ ∀ B : Tight.Table, MetricPose (liftQ B) → Tight.policy a b c out B = B) :=
  ⟨strategy (List.finRange 5) o (by simp),Tight.no_policy⟩

assert_kernel_only ask_agrees
assert_kernel_only sample_agrees
assert_kernel_only four
assert_kernel_only strategy
assert_kernel_only sharp

end TetraStereo.Combinatorics.UniversalStereo.Atlas.Adaptive

import TetraStereo.Combinatorics.HexagonRuntimeQueries

/-!
# Enumerating the binary words with explicit lookup costs

A persistent word consists of key-bit pairs in update order. A cons
extends it in one cell. Reading a bit inspects the list and takes the
first matching key, defaulting to false. Repeated ring occurrences
therefore have exactly the semantics of the original function updates.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime

abbrev Word (I : Type) := List (Ring I × Bool)
variable {I : Type} [DecidableEq I]

def lookupM (w : Word I) (r : Ring I) :=
  (first w (fun a => unitOp (decide (r = a.1)))).localOp fun result =>
    (result.map Prod.snd).getD false

def bits (w : Word I) (r : Ring I) := (lookupM w r).out

def lookupCost (k : ℕ) := loop k 1 + 1

theorem lookupM_steps (w : Word I) (r : Ring I) : (lookupM w r).steps = lookupCost w.length := by
  simp only [lookupM,Meter.localOp,first,unitOp,cells_const,lookupCost]

theorem bits_cons (w : Word I) (r : Ring I) (b : Bool) :
    bits ((r,b)::w) = Function.update (bits w) r b := by
  funext x
  by_cases h : x = r
  · subst x
    simp [bits,lookupM,Meter.localOp,first,unitOp]
  · simp [bits,lookupM,Meter.localOp,first,unitOp,h]

def prepend (tail : List (Word I)) (r : Ring I) (b : Bool) :=
  emit tail (fun w => unitOp ((r,b)::w))

def branch (tail : List (Word I)) (r : Ring I) (b : Option Bool) :=
  match b with
  | some x => prepend tail r x
  | none => append (prepend tail r false) (prepend tail r true)

variable [Fintype I] (G : I → I → Prop) [DecidableRel G]

def wordsM : List (Ring I) → Meter (List (Word I))
  | [] => unitOp [[]]
  | r :: rs =>
    (wordsM rs).next (fun tail => (pinM G r).next (branch tail r))

theorem wordsM_out (rs : List (Ring I)) :
    (wordsM G rs).out.map bits = choices G rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [wordsM,choices]
    simp only [Meter.next,pinM_out,← ih]
    cases pin G r <;>
      simp only [branch,prepend,append,emit,unitOp,List.map_append,List.map_map,
        Function.comp_def,bits_cons]

theorem wordsM_length (rs : List (Ring I)) :
    (wordsM G rs).out.length = 2 ^ free G rs := by
  rw [← choices_length G rs,← wordsM_out,List.length_map]

theorem word_size (rs : List (Ring I)) : ∀ w ∈ (wordsM G rs).out, w.length = rs.length := by
  induction rs with
  | nil => simp [wordsM,unitOp]
  | cons r rs ih =>
    rw [wordsM]
    simp only [Meter.next,pinM_out]
    cases pin G r <;>
      simp only [branch,prepend,append,emit,unitOp,List.mem_append,List.mem_map,
        List.length_cons] <;> grind

def branchCost (n W : ℕ) := pinCost n + (loop W 1 + loop W 1 + W + 1) + 2

def wordCost (n r W : ℕ) := 1 + r * branchCost n W

omit [DecidableEq I] [Fintype I] in
private theorem branch_bound (tail : List (Word I)) (r : Ring I) (b : Option Bool)
    {W : ℕ} (h : tail.length ≤ W) :
    (branch tail r b).steps ≤ loop W 1 + loop W 1 + W + 1 := by
  cases b <;> simp only [branch,prepend,append,emit,unitOp,cells_const,List.length_map]
  · gcongr
  · exact (loop_mono h le_rfl).trans (by omega)

theorem wordsM_bound (rs : List (Ring I)) {W : ℕ} (hw : 2 ^ free G rs ≤ W) :
    (wordsM G rs).steps ≤ wordCost (Fintype.card I) rs.length W := by
  induction rs with
  | nil => simp [wordsM,unitOp,wordCost]
  | cons r rs ih =>
    have ht : 2 ^ free G rs ≤ W := by
      rw [free] at hw
      cases h : pin G r <;> rw [h] at hw
      · simp only [pow_succ] at hw
        omega
      · exact hw
    have hb := branch_bound (wordsM G rs).out r (pin G r)
      (le_trans (wordsM_length G rs).le ht)
    have hi := ih ht
    rw [wordsM]
    simp only [Meter.next,pinM_steps,pinM_out,List.length_cons]
    unfold wordCost branchCost at hi ⊢
    rw [Nat.succ_mul]
    omega

assert_kernel_only lookupM_steps
assert_kernel_only wordsM_out
assert_kernel_only wordsM_length
assert_kernel_only word_size
assert_kernel_only wordsM_bound

end TetraStereo.Combinatorics.HexagonCage.Runtime

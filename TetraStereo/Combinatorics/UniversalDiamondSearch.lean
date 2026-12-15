import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import TetraStereo.KernelOnly

/-!
# Exact finite exclusion for a class of alternating diamond words

The four letter directions have all coordinates equal to ±1. Alternate
the sign of the entire frame after each step. Only the letters one and
three steps back are excluded. The coordinate bounds are necessary for
return to the origin. All four initial letters are enumerated, with no
quotient by rotations, reversal, reflection or cyclic relabelling.
-/

namespace TetraStereo.Combinatorics.Universal.Diamond

abbrev Grid := ℤ × ℤ × ℤ

def direction (j : Fin 4) : Grid :=
  if j = 0 then (1,1,1) else if j = 1 then (1,-1,-1)
  else if j = 2 then (-1,1,-1) else (-1,-1,1)

def ray (s : Bool) (j : Fin 4) : Grid :=
  let a := direction j
  if s then a else (-a.1,-a.2.1,-a.2.2)

def advance (x : Grid) (s : Bool) (j : Fin 4) : Grid :=
  let a := ray s j
  (x.1+a.1,x.2.1+a.2.1,x.2.2+a.2.2)

def Near (x : Grid) (m : ℕ) : Prop :=
  -(m:ℤ) ≤ x.1 ∧ x.1 ≤ m ∧ -(m:ℤ) ≤ x.2.1 ∧ x.2.1 ≤ m ∧
    -(m:ℤ) ≤ x.2.2 ∧ x.2.2 ≤ m

instance (x : Grid) (m : ℕ) : Decidable (Near x m) := by unfold Near; infer_instance

def legal (h : List (Fin 4)) (a : Fin 4) : Bool :=
  h[0]? != some a && h[2]? != some a

def search : ℕ → Grid → Bool → List (Fin 4) → Bool
  | 0,x,_,_ => decide (x = (0,0,0))
  | m+1,x,s,h =>
    decide (Near x (m+1)) &&
      [0,1,2,3].any fun j => legal h j && search m (advance x s j) (!s) (j::h)

/-- Mathematical reachability, with no pruning tests. -/
inductive Closes : ℕ → Grid → Bool → List (Fin 4) → Prop where
  | done (s : Bool) (h : List (Fin 4)) : Closes 0 (0,0,0) s h
  | step {m : ℕ} {x : Grid} {s : Bool} {h : List (Fin 4)} {j : Fin 4}
      (ok : legal h j = true) (rest : Closes m (advance x s j) (!s) (j::h)) :
      Closes (m+1) x s h

variable {m : ℕ} {x : Grid} {s : Bool} {h : List (Fin 4)}

private theorem near_step {j : Fin 4} (hn : Near (advance x s j) m) : Near x (m+1) := by
  have unit : ∀ b k, Near (ray b k) 1 := by decide +kernel
  have hu := unit s j
  simp only [Near,advance] at hn hu ⊢
  omega

theorem Closes.near (hc : Closes m x s h) : Near x m := by
  induction hc with
  | done => decide
  | step _ _ ih => exact near_step ih

theorem Closes.accepted (hc : Closes m x s h) : search m x s h = true := by
  induction hc with
  | done => rfl
  | @step m x s h j ok rest ih =>
    rw [search,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
    exact ⟨near_step rest.near,j,by fin_cases j <;> decide,by rw [Bool.and_eq_true]; exact ⟨ok,ih⟩⟩

theorem search_iff : search m x s h = true ↔ Closes m x s h := by
  refine ⟨?_,Closes.accepted⟩
  induction m generalizing x s h with
  | zero =>
    rw [search,decide_eq_true_eq]
    rintro rfl
    exact .done _ _
  | succ m ih =>
    rw [search,Bool.and_eq_true,List.any_eq_true]
    rintro ⟨_,j,_,he⟩
    rw [Bool.and_eq_true] at he
    exact .step he.1 (ih he.2)

/-- The word history is stored in reverse order. -/
def history (w : ℕ → Fin 4) : ℕ → List (Fin 4)
  | 0 => []
  | k+1 => w k :: history w k

theorem history_legal (w : ℕ → Fin 4) (adj : ∀ k, w k ≠ w (k+1))
    (skip : ∀ k, w k ≠ w (k+3)) (k : ℕ) : legal (history w k) (w k) = true := by
  rcases k with _|_|_|k <;> simp [legal,history,adj,skip]

set_option maxHeartbeats 15000000 in
theorem rejected :
    search 8 (0,0,0) false [] = false ∧
    search 10 (0,0,0) false [] = false ∧
    search 12 (0,0,0) false [] = false := by
  decide +kernel

assert_kernel_only search_iff
assert_kernel_only history_legal
assert_kernel_only rejected

end TetraStereo.Combinatorics.Universal.Diamond

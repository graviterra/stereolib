import TetraStereo.Combinatorics.FourExamples

namespace TetraStereo.Four
open Finset
section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

/-- Each false bit toggles the probe. At even order this is also the parity
    of the true bits. -/
def toggleBits {S : Type} (w : S → Bool) : List S → Bool
  | [] => false
  | i::xs => if w i then toggleBits w xs else !toggleBits w xs

theorem toggle_spec {S : Type} (x : S → Bool) (xs : List S) :
    product xs x = if toggleBits x xs then -1 else 1 := by
  induction xs with
  | nil => simp [nil_prod,toggleBits]
  | cons i xs ih =>
    rw [cons_prod,ih]
    cases b : x i <;> cases e : toggleBits x xs <;> norm_num [toggleBits,spin,b,e]

/-- Integer-only version with a common start and step, implemented by
    recursion on offsets and finite summation. -/
def countBits (xs : List (ZMod n)) (x : ZMod n → Bool) : ℕ :=
  ∑ d : ZMod n, ∑ a : ZMod n, if toggleBits (fun i => x (a+i*d)) xs then 1 else 0

theorem countBits_spec (xs : List (ZMod n)) (x : ZMod n → Bool) :
    countBits xs x = negative xs x := by
  unfold countBits negative
  refine sum_congr rfl fun d _ => sum_congr rfl fun a _ => ?_
  change (if toggleBits (step a d x) xs then 1 else 0) = _
  rw [toggle_spec]
  cases h : toggleBits (step a d x) xs <;> norm_num

def fourBits (u : ZMod n → Bool) (i j r : ZMod n) := countBits [0,i,j,r] u

theorem fourBits_iff : fourBits w = fourBits v ↔ parityCounts 4 w = parityCounts 4 v := by
  constructor
  · intro h
    funext t
    obtain ⟨xs,a⟩ := t
    change negative (0::xs) w = negative (0::xs) v
    match xs with
    | [i,j,r] =>
      rw [← countBits_spec,← countBits_spec]
      exact congrFun (congrFun (congrFun h i) j) r
    | [] | [_] | [_,_] | _::_::_::_::_ => simp only [List.length_cons,List.length_nil] at a; omega
  intro h
  funext i j r
  rw [fourBits,fourBits,countBits_spec,countBits_spec]
  exact congrFun h ⟨[i,j,r],rfl⟩

theorem scalar_iff : fourBits w = fourBits v ↔
    ∀ f : Scalar n, Order raw 4 f → Stable f → f w = f v := by
  rw [fourBits_iff,one_arity (by decide) (by decide),equivalence]

assert_kernel_only countBits_spec
assert_kernel_only scalar_iff

end
end TetraStereo.Four

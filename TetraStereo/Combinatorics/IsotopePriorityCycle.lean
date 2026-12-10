import Mathlib.Order.Basic

/-! A local mass-comparison obstruction. The four symbols belong to one
constitutional rank class. Natural and copy both have unspecified mass number.
All other comparisons use physical weight, in the order light < natural < heavy < copy.
The terminal rows start in the order of two real children followed by one copy. -/
namespace TetraStereo.Combinatorics.IsotopePriorityCycle

inductive Token where
  | light | natural | heavy | copy
  deriving DecidableEq, Repr
open Token

def weight : Token → Nat
  | light => 0 | natural => 1 | heavy => 2 | copy => 3

def unspecified : Token → Bool
  | natural | copy => true | _ => false

def localCmp (x y : Token) : Ordering :=
  if unspecified x && unspecified y then .eq else compare (weight x) (weight y)

/-- Stable descending insertion into a row already processed from the left.
The new item moves left only across strictly lower items. -/
def insertRev (x : Token) : List Token → List Token
  | [] => [x]
  | h :: t => if localCmp h x == .lt then h :: insertRev x t else x :: h :: t

def stable (xs : List Token) : List Token :=
  (xs.foldl (fun rev x => insertRev x rev) []).reverse

def rowCmp : List Token → List Token → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => match localCmp a b with
    | .eq => rowCmp as bs
    | c => c

def A := stable [natural, natural, copy]
def B := stable [natural, light, copy]
def C := stable [heavy, heavy, copy]

theorem sorted_rows : A = [natural, natural, copy] ∧
    B = [natural, copy, light] ∧ C = [copy, heavy, heavy] := by decide

theorem strict_cycle : rowCmp A B = .gt ∧ rowCmp B C = .gt ∧ rowCmp C A = .gt := by decide

/-- A common real-valued or ordinal ranking cannot agree with these three signs. -/
theorem no_transitive_priority {α : Type*} (rel : α → α → Prop)
    (trans : ∀ a b c, rel a b → rel b c → rel a c) (irrefl : ∀ a, ¬rel a a)
    (f : List Token → α) :
    ¬ (∀ a b, rowCmp a b = .gt → rel (f a) (f b)) := by
  intro h
  obtain ⟨hab, hbc, hca⟩ := strict_cycle
  exact irrefl _ (trans _ _ _ (trans _ _ _ (h _ _ hab) (h _ _ hbc)) (h _ _ hca))

/-- Any strict weak ordering which ties a copy with natural C must give the
same answers against specified masses. Stated on any representing total order. -/
theorem determined_by_unspecified {α : Type*} [Preorder α] (f : Token → α)
    (tied : f copy = f natural) (x : Token) :
    (f x < f copy ↔ f x < f natural) ∧ (f copy < f x ↔ f natural < f x) := by
  rw [tied]
  exact ⟨Iff.rfl, Iff.rfl⟩

end TetraStereo.Combinatorics.IsotopePriorityCycle

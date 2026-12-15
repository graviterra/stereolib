import TetraStereo.Combinatorics.HexagonRuntimeMeter
import TetraStereo.Combinatorics.HexagonCageCount

/-!
# Deduplication in time linear in the total label length

Visit labels from right to left. A persistent binary trie returns whether
a label has already occurred in the suffix, while storing it. This keeps
the same occurrences and order as List.dedup, including variable lengths.
One node is inspected and rebuilt per bit and one at the end marker.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime

inductive Trie
  | empty
  | node (marked : Bool) (left right : Trie)

def Trie.mark : Trie → Bool
  | .empty => false
  | .node m _ _ => m

def Trie.child : Trie → Bool → Trie
  | .empty, _ => .empty
  | .node _ l _, false => l
  | .node _ _ r, true => r

def Trie.change (t : Trie) (b : Bool) (s : Trie) : Trie :=
  if b then .node t.mark (t.child false) s else .node t.mark s (t.child true)

def seen : List Bool → Trie → Bool
  | [], t => t.mark
  | b :: w, t => seen w (t.child b)

def insertM : List Bool → Trie → Meter (Bool × Trie)
  | [], t => unitOp (t.mark,.node true (t.child false) (t.child true))
  | b :: w, t =>
    (insertM w (t.child b)).localOp (fun x => (x.1,t.change b x.2))

theorem insertM_old (w : List Bool) (t : Trie) : (insertM w t).out.1 = seen w t := by
  induction w generalizing t with
  | nil => rfl
  | cons b w ih => exact ih _

theorem insertM_seen (w v : List Bool) (t : Trie) :
    seen v (insertM w t).out.2 = true ↔ v = w ∨ seen v t = true := by
  induction w generalizing t v with
  | nil =>
    cases v with
    | nil => simp [seen,insertM,unitOp,Trie.mark]
    | cons c v => cases c <;> simp [seen,insertM,unitOp,Trie.child]
  | cons b w ih =>
    cases v with
    | nil => cases b <;> simp [insertM,Meter.localOp,seen,Trie.mark,Trie.change]
    | cons c v =>
      cases b <;> cases c <;> simp [seen,insertM,Meter.localOp,Trie.change,Trie.child,ih]

theorem insertM_steps (w : List Bool) (t : Trie) : (insertM w t).steps = w.length+1 := by
  induction w generalizing t with
  | nil => rfl
  | cons b w ih => exact congrArg Nat.succ (ih _)

def key (x : Label) := x.2 :: x.1

theorem key_inj (a b : Label) : key a = key b ↔ a = b := by
  simp only [key,List.cons.injEq]
  exact ⟨fun h => Prod.ext h.2 h.1,fun h => by rw [h]; simp⟩

def rememberM : List Label → Meter (Trie × List Label)
  | [] => unitOp (.empty,[])
  | x :: xs =>
    (rememberM xs).next fun s =>
    (insertM (key x) s.1).localOp fun p => (p.2, if p.1 then s.2 else x::s.2)

def distinctM (xs : List Label) := (rememberM xs).localOp Prod.snd

theorem rememberM_spec (xs : List Label) :
    (∀ y, seen (key y) (rememberM xs).out.1 = true ↔ y ∈ xs) ∧
    (rememberM xs).out.2 = xs.dedup := by
  induction xs with
  | nil =>
    have he (w : List Bool) : seen w .empty = false := by
      induction w with
      | nil => rfl
      | cons _ _ ih => exact ih
    simp [rememberM,unitOp,he]
  | cons x xs ih =>
    simp only [rememberM,Meter.next,Meter.localOp,insertM_seen,key_inj,insertM_old,
      ih.1,ih.2,List.mem_cons,List.dedup_cons]
    refine ⟨fun _ => trivial,?_⟩
    by_cases h : x ∈ xs <;> simp [h]

theorem distinctM_out (xs : List Label) : (distinctM xs).out = xs.dedup :=
  (rememberM_spec xs).2

theorem rememberM_bound {r : ℕ} (xs : List Label) (h : ∀ x ∈ xs, x.1.length ≤ r) :
    (rememberM xs).steps ≤ 1 + xs.length*(r+4) := by
  induction xs with
  | nil => simp [rememberM,unitOp]
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := h x (by simp)
    rw [rememberM]
    simp only [Meter.next,Meter.localOp,insertM_steps,key,List.length_cons,Nat.succ_mul]
    omega

theorem distinctM_bound {r : ℕ} (xs : List Label) (h : ∀ x ∈ xs, x.1.length ≤ r) :
    (distinctM xs).steps ≤ 2 + xs.length*(r+4) := by
  have hh := rememberM_bound xs h
  simp only [distinctM,Meter.localOp]
  omega

assert_kernel_only insertM_seen
assert_kernel_only distinctM_out
assert_kernel_only distinctM_bound

end TetraStereo.Combinatorics.HexagonCage.Runtime

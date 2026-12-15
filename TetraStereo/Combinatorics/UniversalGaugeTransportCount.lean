import TetraStereo.Combinatorics.UniversalGaugeTransport
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Counting coherent systems by independent midpoint values

Choose the representative whose first bit is false from each orbit
of word complementation. Its remaining n bits index the orbit. The
all-false representative is already fixed by anchoring. Each remaining
representative contributes one independent bit per midpoint, regardless
of the size of the blocks.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Transport

variable {n k m : ℕ}

abbrev Nonzero (n : ℕ) := {v : Word n // v ≠ origin}
abbrev Code (n m : ℕ) := Fin m → Nonzero n → Bool

def representative (v : Word n) : Word (n+1) := Fin.cons false v

def orbit (w : Word (n+1)) : Word n := fun i => w i.succ ^^ w 0

theorem orbit_flip (w : Word (n+1)) : orbit (flip w) = orbit w := by
  funext i
  simp only [orbit,flip]
  cases w i.succ <;> cases w 0 <;> rfl

theorem orbit_rep (v : Word n) : orbit (representative v) = v := by
  funext i
  simp [orbit,representative]

theorem rep_orbit (w : Word (n+1)) :
    representative (orbit w) = if w 0 then flip w else w := by
  funext i
  cases i using Fin.cases with
  | zero => cases h : w 0 <;> simp [representative,h,flip]
  | succ i => cases h : w 0 <;> simp [representative,orbit,h,flip]

theorem rep_origin : representative (origin : Word n) = origin := by
  funext i
  cases i using Fin.cases <;> simp [representative,origin]

def entry (f : Code n m) (t : Fin m) (v : Word n) :=
  if h : v = origin then false else f t ⟨v,h⟩

def restore (k : ℕ) (f : Code n m) (w : Word (n+1)) : Mask (n+1) k m
  | .inl (i,_) => w i
  | .inr t => w 0 ^^ entry f t (orbit w)

theorem restore_anchored (k : ℕ) (f : Code n m) : Anchored (restore k f) := by
  refine ⟨?_,fun _ _ _ => rfl,?_⟩
  · rintro (⟨i,j⟩|t)
    · rfl
    have zero : orbit (origin : Word (n+1)) = origin := by funext i; rfl
    simp only [restore,zero,entry]
    rfl
  intro w t
  simp only [restore,orbit_flip]
  change ((!w 0) ^^ entry f t (orbit w)) = !(w 0 ^^ entry f t (orbit w))
  cases w 0 <;> cases entry f t (orbit w) <;> rfl

def record (g : Frame (n+1) k m) : Code n m :=
  fun t v => g (representative v.val) (.inr t)

theorem record_restore (k : ℕ) (f : Code n m) : record (restore k f) = f := by
  funext t v
  simp only [record,restore,orbit_rep,entry,dif_neg v.property]
  simp [representative]

theorem restore_record {g : Frame (n+1) k m} (h : Anchored g) :
    restore k (record g) = g := by
  have lookup (t : Fin m) (v : Word n) :
      entry (record g) t v = g (representative v) (.inr t) := by
    unfold entry
    split
    · subst v
      rw [rep_origin,h.1]
    rfl
  funext w s
  rcases s with ⟨i,j⟩|t
  · exact (h.2.1 w i j).symm
  rw [restore,lookup,rep_orbit]
  cases t0 : w 0 <;> simp [h.2.2]

def codeEquiv (n k m : ℕ) : Frames (n+1) k m ≃ Code n m where
  toFun g := record g.val
  invFun f := ⟨restore k f,restore_anchored k f⟩
  left_inv g := Subtype.ext (restore_record g.property)
  right_inv := record_restore k

def systemEquiv (n k m : ℕ) : Systems (n+1) k m ≃ Code n m :=
  (frameEquiv _ _ _).trans (codeEquiv n k m)

theorem orbit_count (n : ℕ) : Nat.card (Nonzero n) = 2^n - 1 := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {v : Word n // ¬v = origin} = _
  rw [Fintype.card_subtype_compl (fun v : Word n => v = origin)]
  simp [Word]

theorem system_count (n k m : ℕ) :
    Nat.card (Systems (n+1) k m) = 2^(m*(2^n-1)) := by
  rw [Nat.card_congr (systemEquiv n k m)]
  unfold Code
  rw [Nat.card_fun,Nat.card_fun,orbit_count,Nat.card_fin,
    show Nat.card Bool = 2 by simp,← pow_mul,mul_comm _ m]

theorem count_72 : Nat.card (Systems 12 5 12) = 2^24564 :=
  (system_count 11 5 12).trans (congrArg (fun z : ℕ => 2^z)
    (show 12*(2^11-1) = 24564 by decide +kernel))

/-- The count transfers to an optimality relation through the exact
pairwise rule, including its requirement on the constant words. -/
theorem count_of_rule
    (optimal : Word (n+1) → Word (n+1) → Mask (n+1) k m → Prop)
    (rule : ∀ w v a, optimal w v a ↔ Rule w v a) :
    Nat.card {p : Family (n+1) k m // Coherent p ∧ ∀ w v, optimal w v (p w v)}
      = 2^(m*(2^n-1)) := by
  simp only [rule]
  exact system_count n k m

assert_kernel_only restore_anchored
assert_kernel_only record_restore
assert_kernel_only restore_record
assert_kernel_only systemEquiv
assert_kernel_only orbit_count
assert_kernel_only system_count
assert_kernel_only count_72
assert_kernel_only count_of_rule
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Transport

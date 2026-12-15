import TetraStereo.Combinatorics.UniversalGaugeTransportCount
import Mathlib.Algebra.Group.Fin.Basic

/-!
# A parity obstruction to a symmetric choice of transport

Number midpoint j immediately before block j. Reversing the cyclic
order about midpoint zero sends block i to n−1−i and midpoint j to −j.
This is an additional index symmetry. No assertion about an isometry
of measured coordinates is required.

For even n the reversal interchanges a word with its complement while
fixing the origin and a midpoint. This contradicts the anchoring law.
For odd n each midpoint can use the diametrically opposite lift,
giving a system respecting both reversal and every cyclic shift.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Transport

variable {n k : ℕ}

def reverseSite : Site n k n → Site n k n
  | .inl (i,j) => .inl (i.rev,j.rev)
  | .inr i => .inr (-i)

def shiftSite (t : Fin n) : Site n k n → Site n k n
  | .inl (i,j) => .inl (i+t,j)
  | .inr i => .inr (i+t)

def Reverses (p : Family n k n) :=
  ∀ w v s, p (w ∘ Fin.rev) (v ∘ Fin.rev) s = p w v (reverseSite s)

def Rotates (p : Family n k n) :=
  ∀ t w v s, p (fun i => w (i+t)) (fun i => v (i+t)) s = p w v (shiftSite t s)

theorem even_obstruction [NeZero n] (even : n % 2 = 0) {p : Family n k n}
    (valid : Valid p) : ¬ Reverses p := by
  intro respect
  let w : Word n := fun i => decide (i.val < n/2)
  have anti : w ∘ Fin.rev = flip w := by
    funext i
    simp only [Function.comp_apply,w,Fin.val_rev,flip]
    by_cases lo : i.val < n/2
    · rw [decide_eq_false (by omega : ¬ n-(i.val+1) < n/2),decide_eq_true lo]; rfl
    rw [decide_eq_true (by omega : n-(i.val+1) < n/2),decide_eq_false lo]; rfl
  have eq := respect origin w (.inr 0)
  rw [anti,reverseSite,neg_zero,show (origin : Word n) ∘ Fin.rev = origin from rfl,
    valid.anchor.2.2] at eq
  cases val : p origin w (.inr 0) <;> simp [val] at eq

def follow (r : Fin n) (w : Word n) : Mask n k n
  | .inl (i,_) => w i
  | .inr i => w (r+i)

theorem follow_valid (r : Fin n) : Valid (transport (follow (k := k) r)) := by
  apply Anchored.valid
  refine ⟨?_,fun _ _ _ => rfl,fun _ _ => rfl⟩
  rintro (⟨_,_⟩|_) <;> rfl

theorem follow_rotates (r : Fin n) : Rotates (transport (follow (k := k) r)) := by
  rintro t w v (⟨i,j⟩|i)
  · rfl
  simp only [transport,follow,shiftSite,add_assoc]

theorem follow_reverses [NeZero n] (r : Fin n) (fixed : r.rev = r) :
    Reverses (transport (follow (k := k) r)) := by
  rintro w v (⟨i,j⟩|i)
  · rfl
  simp only [transport,follow,reverseSite,Function.comp_apply,Fin.rev_add,fixed,sub_eq_add_neg]

theorem symmetry_iff (n k : ℕ) [NeZero n] :
    (∃ p : Family n k n, Valid p ∧ Rotates p ∧ Reverses p) ↔ n % 2 = 1 := by
  have nz := NeZero.ne n
  constructor
  · rintro ⟨p,valid,_,respect⟩
    by_contra h
    exact even_obstruction (by omega) valid respect
  intro odd
  let r : Fin n := ⟨n/2,by omega⟩
  have fixed : r.rev = r := by
    apply Fin.ext
    simp only [Fin.val_rev,r]
    omega
  exact ⟨_,follow_valid r,follow_rotates r,follow_reverses r fixed⟩

theorem no_reversal_72 {p : Family 12 5 12} (valid : Valid p) : ¬ Reverses p :=
  even_obstruction (by decide) valid

assert_kernel_only even_obstruction
assert_kernel_only follow_valid
assert_kernel_only follow_rotates
assert_kernel_only follow_reverses
assert_kernel_only symmetry_iff
assert_kernel_only no_reversal_72
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Transport

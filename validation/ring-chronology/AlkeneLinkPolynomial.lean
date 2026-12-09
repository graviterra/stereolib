import Init

/-! Coefficients of the two-strand bracket recurrence. With e² = δe and
δ = -A² - A⁻², (A I + A⁻¹ e)^n has I-coefficient A^n. Its e-coefficient
satisfies the recurrence below. Closure evaluates I to δ and e to 1.
Even positive two-strand braid diagrams have zero self-crossing writhe.
The geometric interpretation uses the classical bracket invariance theorem. -/
namespace TwoStrandBracket

def mon (a k : Int) : Int := if k = a then 1 else 0

def channel : Nat → Int → Int
  | 0, _ => 0
  | n+1, k => mon ((n : Int)-1) k - channel n (k+3)

def closure (n : Nat) (k : Int) : Int :=
  -mon ((n : Int)+2) k - mon ((n : Int)-2) k + channel n k

theorem channelAbove (n : Nat) (k : Int) (h : k > (n : Int)-2) : channel n k = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [channel, ih (k+3) (by omega)]
    simp [mon, show k ≠ (n : Int)-1 by omega]

theorem lowestChannel (n : Nat) : channel (n+1) (2-3*((n : Int)+1)) ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [channel]
    have h : 2-3*((n.succ : Int)+1) ≠ (n.succ : Int)-1 := by omega
    have he : 2-3*((n.succ : Int)+1)+3 = 2-3*((n : Int)+1) := by omega
    simp only [mon, if_neg h, he]
    omega

theorem closureAbove (n : Nat) (k : Int) (h : k > (n : Int)+2) : closure n k = 0 := by
  simp [closure, mon, show k ≠ (n : Int)+2 by omega, show k ≠ (n : Int)-2 by omega,
    channelAbove n k (by omega)]

theorem closureLowestOccupied (n : Nat) (h : n ≥ 2) : closure n (2-3*(n : Int)) ≠ 0 := by
  cases n with
  | zero => omega
  | succ t =>
    have hp : 2-3*(t.succ : Int) ≠ (t.succ : Int)+2 := by omega
    have hm : 2-3*(t.succ : Int) ≠ (t.succ : Int)-2 := by omega
    simp only [closure, mon, if_neg hp, if_neg hm, Int.neg_zero, Int.sub_zero, Int.zero_add]
    exact lowestChannel t

/-- An explicit coefficient distinguishes every even closure of order ≥ 4
from its exponent-reversed mirror. -/
theorem higherEvenMirror (m : Nat) (h : 2 ≤ m) :
    ∃ k : Int, closure (2*m) k ≠ closure (2*m) (-k) := by
  refine ⟨2-3*((2*m : Nat) : Int), ?_⟩
  rw [closureAbove (2*m) (-(2-3*((2*m : Nat) : Int))) (by omega)]
  exact closureLowestOccupied _ (by omega)

/-- The unlabelled Hopf case is the exceptional nontrivial even closure. -/
theorem hopfMirror (k : Int) : closure 2 k = closure 2 (-k) := by
  simp [closure, channel, mon]
  repeat
    split <;> try omega
  all_goals omega

end TwoStrandBracket

import Lean.Elab.Tactic.Omega
import TetraStereo.KernelOnly

/-! # Exact fibers of a common residual

At each block the hidden signs are encoded by an integer digit from zero
through a prescribed maximum. A legal visible input has a representative
with a common residual of +1 or -1. These theorems work at the digit level.
-/

namespace TetraStereo.Combinatorics.ContactSharedResidual

variable {I : Type} {s b q v p : I → Int} {r t lo hi : Int}

def Fits (b q : I → Int) : Prop := ∀ i, 0 ≤ q i ∧ q i ≤ b i

def score (s b q : I → Int) (i : I) : Int := s i - 4 * q i + 2 * b i

def Joint (s b q : I → Int) (r : Int) : Prop :=
  Fits b q ∧ ∀ i, score s b q i = r

def IsSign (r : Int) : Prop := r = 1 ∨ r = -1

def shift (q : I → Int) (z : Int) : I → Int := fun i => q i + z

/-- Canonical single-block representatives detect exactly the common product. -/
theorem common_iff (h : Fits b q) (hp : ∀ i, IsSign (p i))
    (rep : ∀ i, score s b q i = p i) :
    (∃ v t, Joint s b v t) ↔ ∀ i j, p i = p j := by
  constructor
  · rintro ⟨v, t, _, hv⟩ i j
    have a := rep i
    have c := rep j
    have d := hv i
    have e := hv j
    have f := hp i
    have g := hp j
    unfold score at a c d e
    unfold IsSign at f g
    omega
  · intro same
    by_cases inhabited : Nonempty I
    · obtain ⟨i⟩ := inhabited
      exact ⟨q, p i, h, fun j => (rep j).trans (same j i)⟩
    · exact ⟨q, 0, h, fun j => False.elim (inhabited ⟨j⟩)⟩

/-- With a common residual sign, the hidden digits are uniquely determined. -/
theorem unique_digits (a : Joint s b q r) (c : Joint s b v t)
    (hr : IsSign r) (ht : IsSign t) : v = q := by
  funext i
  have h := a.2 i
  have g := c.2 i
  unfold score at h g
  unfold IsSign at hr ht
  omega

/-- Even without a common residual sign, all witnesses lie on one diagonal. -/
theorem diagonal (i : I) (a : Joint s b q r) (c : Joint s b v t) :
    v = shift q (v i - q i) ∧ t = r - 4 * (v i - q i) := by
  have h := a.2 i
  have g := c.2 i
  unfold score at h g
  constructor
  · funext j
    have x := a.2 j
    have y := c.2 j
    unfold score at x y
    unfold shift
    omega
  · omega

/-- Lower and upper slacks may attain their minima on different blocks. -/
theorem interval (a : Joint s b q r)
    (L : ∀ i, lo ≤ q i) (U : ∀ i, hi ≤ b i - q i)
    (left : ∃ i, lo = q i) (right : ∃ i, hi = b i - q i) (z : Int) :
    Joint s b (shift q z) (r - 4 * z) ↔ -lo ≤ z ∧ z ≤ hi := by
  constructor
  · intro w
    obtain ⟨i, h⟩ := left
    obtain ⟨j, g⟩ := right
    have x := (w.1 i).1
    have y := (w.1 j).2
    unfold shift at x y
    omega
  · rintro ⟨x, y⟩
    constructor
    · intro i
      have l := L i
      have u := U i
      unfold shift
      omega
    · intro i
      have h := a.2 i
      unfold score at *
      unfold shift
      omega

/-- No two parameters label the same tuple of hidden digits. -/
theorem shift_injective (i : I) (h : shift q r = shift q t) : r = t := by
  have e := congrFun h i
  unfold shift at e
  omega

/-- For one-bit counters ambiguity is precisely a constant hidden word. -/
theorem second_iff (i : I) (a : Joint s (fun _ => 1) q r) :
    (∃ v t, Joint s (fun _ => 1) v t ∧ v ≠ q) ↔ ∀ j, q j = q i := by
  constructor
  · rintro ⟨v, t, c, ne⟩ j
    have d := (diagonal i a c).1
    have z : v i ≠ q i := by
      intro e
      apply ne
      funext k
      have h := congrFun d k
      unfold shift at h
      omega
    have h := congrFun d j
    unfold shift at h
    have w := a.1 j
    have x := a.1 i
    have y := c.1 j
    have g := c.1 i
    dsimp only at w x y g
    omega
  · intro constant
    refine ⟨fun j => 1 - q j, r - 4 * (1 - 2 * q i), ⟨?_, ?_⟩, ?_⟩
    · intro j
      have f := a.1 j
      dsimp only at f ⊢
      omega
    · intro j
      have f := a.2 j
      have g := constant j
      unfold score at *
      dsimp only at f ⊢
      omega
    · intro h
      have e := congrFun h i
      change 1 - q i = q i at e
      omega

assert_kernel_only TetraStereo.Combinatorics.ContactSharedResidual.common_iff
assert_kernel_only TetraStereo.Combinatorics.ContactSharedResidual.unique_digits
assert_kernel_only TetraStereo.Combinatorics.ContactSharedResidual.diagonal
assert_kernel_only TetraStereo.Combinatorics.ContactSharedResidual.interval
assert_kernel_only TetraStereo.Combinatorics.ContactSharedResidual.shift_injective
assert_kernel_only TetraStereo.Combinatorics.ContactSharedResidual.second_iff

end TetraStereo.Combinatorics.ContactSharedResidual

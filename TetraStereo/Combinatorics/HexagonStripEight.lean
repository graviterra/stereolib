import Mathlib.SetTheory.Cardinal.Finite
import TetraStereo.KernelOnly

/-!
# Counting local orientations when interior signs alternate

Only the L−1 actual sites are counted. Arbitrary values of the representing
function outside this finite index set are forgotten. The sign on each end
and the first interior sign give a canonical three-bit encoding.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

/-- Restrictions of words satisfying P to the actual internal A sites. -/
def Recorded (L : ℕ) (P : (ℕ → Bool) → Prop) :=
  {w : Fin (L-1) → Bool // ∃ v, P v ∧ ∀ i : Fin (L-1), w i = v i.val}

private def alternate (b : Bool) : ℕ → Bool
  | 0 => b
  | i+1 => !(alternate b i)

private def expand (L : ℕ) (p : Bool × Bool × Bool) (i : ℕ) : Bool :=
  if i = 0 then p.1 else if i = L-2 then p.2.2 else alternate p.2.1 (i-1)

private theorem expand_ok {L : ℕ} (p : Bool × Bool × Bool)
    (i : ℕ) (hi : 1 ≤ i) (hl : i+4 ≤ L) :
    expand L p i ≠ expand L p (i+1) := by
  rw [expand, if_neg (by omega), if_neg (by omega),
    expand, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  conv => rhs; arg 2; rw [show i = i-1+1 by omega]
  rw [alternate]
  cases alternate p.2.1 (i-1) <;> decide

private theorem determined {L : ℕ} (v : ℕ → Bool)
    (hv : ∀ i, 1 ≤ i → i+4 ≤ L → v i ≠ v (i+1))
    (i : ℕ) (hl : i < L-1) :
    expand L (v 0, v 1, v (L-2)) i = v i := by
  unfold expand
  split
  next h => rw [h]
  split
  next h => rw [h]
  next hn =>
    change alternate (v 1) (i-1) = v i
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [Nat.succ_sub_one]
    have hh (n : ℕ) (hsmall : n+4 ≤ L) : alternate (v 1) n = v (n+1) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [alternate, ih (by omega)]
        have diff := hv (n+1) (by omega) (by omega)
        cases hu : v (n+1) <;> cases hw : v (n+1+1) <;>
          simp [hu,hw] at diff ⊢
    exact hh j (by omega)

/-- On at least four marked sites the first, second, and last signs
are independent. Together they determine the full marked word. -/
def three_signs {L : ℕ} (hL : 5 ≤ L) (P : (ℕ → Bool) → Prop)
    (h : ∀ v, P v ↔ ∀ i, 1 ≤ i → i+4 ≤ L → v i ≠ v (i+1)) :
    Recorded L P ≃ Bool × Bool × Bool where
  toFun w := (w.val ⟨0,by omega⟩, w.val ⟨1,by omega⟩, w.val ⟨L-2,by omega⟩)
  invFun p := ⟨fun i => expand L p i.val, expand L p, (h _).mpr (expand_ok p), fun _ => rfl⟩
  left_inv w := by
    rcases w with ⟨f,v,hv,he⟩
    apply Subtype.ext
    funext i
    change expand L (f ⟨0,by omega⟩, f ⟨1,by omega⟩, f ⟨L-2,by omega⟩) i.val = f i
    rw [he, he, he, he]
    exact determined v ((h v).mp hv) i i.isLt
  right_inv p := by
    change (expand L p 0, expand L p 1, expand L p (L-2)) = p
    simp [expand,alternate,show 1 ≠ L-2 by omega,show L-2 ≠ 0 by omega]

theorem card_of_alternation {L : ℕ} (hL : 5 ≤ L) (P : (ℕ → Bool) → Prop)
    (h : ∀ v, P v ↔ ∀ i, 1 ≤ i → i+4 ≤ L → v i ≠ v (i+1)) :
    Nat.card (Recorded L P) = 8 := by
  rw [Nat.card_congr (three_signs hL P h), Nat.card_eq_fintype_card]
  simp

assert_kernel_only card_of_alternation

end TetraStereo.Combinatorics.HexagonStrip

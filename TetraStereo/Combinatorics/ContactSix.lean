import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import TetraStereo.Combinatorics.ContactReserve

/-! # Edge reserves for the six-check construction

On seven vertices a single list of 52 low columns suffices for all
missing ranks from zero to three. At higher rank, the one remaining
demand type needs either the 0123 column or the two columns 0126, 0236.
Both finite cut estimates below are checked by kernel reduction. A list
permutation accounts for the original edge order and additional edges.
-/

namespace TetraStereo.Combinatorics.ContactSix

open Finset ContactEuler ContactFlow ContactReserve

abbrev V := Fin 7
abbrev Edge := V × V
abbrev Options := Edge × Edge

/-- A pair is routed through its cyclic midpoint. -/
def midpoint (a b : V) : Options :=
  let p : V := ⟨((a.val + b.val) * 4) % 7, by omega⟩
  ((p, a), (p, b))

/-- A quadruple in increasing order offers its two diagonals. -/
def diagonals (a b c d : V) : Options := ((a, c), (b, d))

/-- All pairs except 01, 02, 12 and all quadruples except 3456. -/
def low : List Options :=
  [midpoint 0 3, midpoint 0 4, midpoint 0 5, midpoint 0 6,
   midpoint 1 3, midpoint 1 4, midpoint 1 5, midpoint 1 6,
   midpoint 2 3, midpoint 2 4, midpoint 2 5, midpoint 2 6,
   midpoint 3 4, midpoint 3 5, midpoint 3 6, midpoint 4 5, midpoint 4 6, midpoint 5 6,
   diagonals 0 1 2 3, diagonals 0 1 2 4, diagonals 0 1 2 5, diagonals 0 1 2 6,
   diagonals 0 1 3 4, diagonals 0 1 3 5, diagonals 0 1 3 6, diagonals 0 1 4 5,
   diagonals 0 1 4 6, diagonals 0 1 5 6, diagonals 0 2 3 4, diagonals 0 2 3 5,
   diagonals 0 2 3 6, diagonals 0 2 4 5, diagonals 0 2 4 6, diagonals 0 2 5 6,
   diagonals 0 3 4 5, diagonals 0 3 4 6, diagonals 0 3 5 6, diagonals 0 4 5 6,
   diagonals 1 2 3 4, diagonals 1 2 3 5, diagonals 1 2 3 6, diagonals 1 2 4 5,
   diagonals 1 2 4 6, diagonals 1 2 5 6, diagonals 1 3 4 5, diagonals 1 3 4 6,
   diagonals 1 3 5 6, diagonals 1 4 5 6, diagonals 2 3 4 5, diagonals 2 3 4 6,
   diagonals 2 3 5 6, diagonals 2 4 5 6]

def quad : List Options := [diagonals 0 1 2 3]

/-- The second quadruple uses the high-rank pairing 02 or 36. -/
def auxiliary : List Options := [diagonals 0 1 2 6, ((0, 2), (3, 6))]

def crossing (p : V → Bool) (e : Edge) := p e.1 ^^ p e.2

def forced (p : V → Bool) : List Options → ℕ
  | [] => 0
  | o :: L => (if crossing p o.1 && crossing p o.2 then 1 else 0) + forced p L

def side (p : V → Bool) : ℕ := (univ.filter fun i => p i = true).card

def net (p : V → Bool) : ℤ :=
  (if p 0 then 1 else 0) + (if p 1 then 1 else 0) -
    (if p 2 then 1 else 0) - (if p 3 then 1 else 0)

private theorem seven (p : V → Bool) :
    p = ![p 0, p 1, p 2, p 3, p 4, p 5, p 6] := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 4096 in
private theorem low_table : ∀ a b c d e f g : Bool,
    let p : V → Bool := ![a, b, c, d, e, f, g]
    side p ≤ 3 → 3 * side p ≤ forced p low + 1 := by decide +kernel

theorem low_cut (p : V → Bool) (small : side p ≤ 3) :
    3 * side p ≤ forced p low + 1 := by
  rw [seven p] at small ⊢
  exact low_table _ _ _ _ _ _ _ small

private theorem high_table : ∀ a b c d e f g : Bool,
    let p : V → Bool := ![a, b, c, d, e, f, g]
    |net p| ≤ (forced p quad : ℤ) + 1 ∧ |net p| ≤ (forced p auxiliary : ℤ) + 1 := by
  decide +kernel

theorem high_cut (p : V → Bool) :
    |net p| ≤ (forced p quad : ℤ) + 1 ∧ |net p| ≤ (forced p auxiliary : ℤ) + 1 := by
  rw [seven p]
  exact high_table _ _ _ _ _ _ _

/-- One occurrence for every required pair of options, in any order.
Other selected edges are unrestricted. -/
def Supplies (L : List Options) (es : List Edge) : Prop :=
  ∃ chosen extra, es.Perm (chosen ++ extra) ∧
    List.Forall₂ (fun o e => e = o.1 ∨ e = o.2) L chosen

def mask (S : Finset V) (i : V) : Bool := decide (i ∈ S)

private theorem side_mask (S : Finset V) : side (mask S) = S.card := by
  have eq : (univ.filter fun i => mask S i = true) = S := by ext; simp [mask]
  exact congrArg Finset.card eq

private theorem cut_perm (S : Finset V) {es fs : List Edge} (h : es.Perm fs) :
    cut es S = cut fs S := by
  induction h with
  | nil => rfl
  | cons e h ih => rw [cut, cut, ih]
  | swap a b es => simp only [cut]; omega
  | trans _ _ ih jk => exact ih.trans jk

private theorem cut_nonneg (S : Finset V) (es : List Edge) : 0 ≤ cut es S := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [cut]
    apply add_nonneg _ ih
    unfold crosses
    split <;> split <;> omega

theorem forced_le {L : List Options} {es : List Edge} (supply : Supplies L es)
    (S : Finset V) : (forced (mask S) L : ℤ) ≤ cut es S := by
  obtain ⟨chosen, extra, perm, valid⟩ := supply
  rw [cut_perm S perm]
  have one (e : Edge) : crossing (mask S) e = true → crosses e S = 1 := by
    by_cases a : e.1 ∈ S <;> by_cases b : e.2 ∈ S <;> simp [crossing, mask, crosses, a, b]
  clear perm
  induction valid with
  | nil => exact cut_nonneg S extra
  | @cons o e l r h _ ih =>
    rw [List.cons_append, cut, forced, Nat.cast_add]
    apply add_le_add _ ih
    split
    · rename_i yes
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp yes
      rcases h with rfl | rfl
      · rw [one _ a]; simp
      · rw [one _ b]; simp
    · simp only [Nat.cast_zero]
      unfold crosses
      split <;> split <;> omega

/-- All low ranks work even with the uniform per-vertex bound three. -/
theorem low_orient {es : List Edge} {f : V → ℤ} (supply : Supplies low es)
    (zero : (∑ i, f i) = 0) (parity : DegreeParity es f) (bound : ∀ i, |f i| ≤ 3) :
    Signed es f := by
  apply reserve (fun _ => 3) zero parity bound
  intro S _ small
  have size : S.card ≤ 3 := by simpa [V] using small
  have h := low_cut (mask S) (by rw [side_mask]; exact size)
  rw [side_mask] at h
  have le := forced_le supply S
  rw [sum_const, nsmul_eq_mul]
  omega

/-- Positive at a and b, negative at c and d. -/
def term (a b c d i : V) : ℤ := incidence (a, c) i + incidence (b, d) i

def Q := term 0 1 2 3

def A := term 0 5 4 6

def B := term 1 3 2 4

private theorem term_total (a b c d : V) : (∑ i, term a b c d i) = 0 := by
  simp [term, incidence, unit, sum_add_distrib, sum_sub_distrib]

private theorem term_bounds : ∀ i : V, |Q i| ≤ 1 ∧ |A i| ≤ 1 ∧ |B i| ≤ 1 := by
  decide +kernel

private theorem scale_bound {u v : ℤ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
  rw [abs_le] at hu hv ⊢
  rcases (show u = -1 ∨ u = 0 ∨ u = 1 by omega) with rfl | rfl | rfl <;> omega

/-- Three residual types after opposite sign cancellation. Every coefficient
may independently be -1, 0, or 1, even when fewer types actually occur. -/
def demand (u v w : ℤ) (i : V) := u * Q i + v * A i + w * B i

theorem low_signed {es : List Edge} (supply : Supplies low es)
    (u v w : ℤ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (parity : DegreeParity es (demand u v w)) : Signed es (demand u v w) := by
  apply low_orient supply _ parity
  · intro i
    obtain ⟨a, b, c⟩ := term_bounds i
    have x := abs_le.mp (scale_bound hu a)
    have y := abs_le.mp (scale_bound hv b)
    have z := abs_le.mp (scale_bound hw c)
    rw [demand, abs_le]
    omega
  · simp only [demand, sum_add_distrib, ← mul_sum, Q, A, B, term_total, mul_zero, add_zero]

private theorem q_sum (S : Finset V) : (∑ i ∈ S, Q i) = net (mask S) := by
  simp [Q, term, incidence, unit, sum_add_distrib, sum_sub_distrib, net, mask]
  omega

/-- In higher ranks the only uncancelled term is Q up to sign. A demand
of magnitude two needs at least one guaranteed crossing, since parity
forces a second crossing. -/
theorem high_signed {es : List Edge} (supply : Supplies quad es ∨ Supplies auxiliary es)
    (u : ℤ) (hu : |u| ≤ 1) (parity : DegreeParity es (fun i => u * Q i)) :
    Signed es (fun i => u * Q i) := by
  refine (signed_iff_cuts es _).mpr ⟨parity, ?_⟩
  intro S
  have slack : |net (mask S)| ≤ cut es S + 1 := by
    obtain ⟨q, aux⟩ := high_cut (mask S)
    rcases supply with h | h <;> have := forced_le h S <;> omega
  have congr := cut_parity parity S
  rw [← mul_sum, q_sum] at congr ⊢
  rw [abs_le] at slack hu ⊢
  rcases (show u = -1 ∨ u = 0 ∨ u = 1 by omega) with rfl | rfl | rfl <;> omega

/-- The two reduced cases leave only the reserve occurrence condition,
the residual demand decomposition and vertex parity to be supplied by
the binary encoding. Extra edges and the original list order are allowed. -/
def Reduced (es : List Edge) (f : V → ℤ) : Prop :=
  (Supplies low es ∧ ∃ u v w, |u| ≤ 1 ∧ |v| ≤ 1 ∧ |w| ≤ 1 ∧ f = demand u v w) ∨
  ((Supplies quad es ∨ Supplies auxiliary es) ∧ ∃ u : ℤ, |u| ≤ 1 ∧ f = fun i => u * Q i)

theorem six_orientation {es : List Edge} {f : V → ℤ} (cases : Reduced es f)
    (parity : DegreeParity es f) :
    ∃ signs : List ℤ, signs.length = es.length ∧ (∀ s ∈ signs, Sign s) ∧
      ∀ v, f v = (List.zipWith (fun s e => s * incidence e v) signs es).sum := by
  apply (signed_iff_list es f).mp
  rcases cases with ⟨s, u, v, w, hu, hv, hw, rfl⟩ | ⟨s, u, hu, rfl⟩
  · exact low_signed s u v w hu hv hw parity
  · exact high_signed s u hu parity

assert_kernel_only TetraStereo.Combinatorics.ContactSix.low_cut
assert_kernel_only TetraStereo.Combinatorics.ContactSix.high_cut
assert_kernel_only TetraStereo.Combinatorics.ContactSix.forced_le
assert_kernel_only TetraStereo.Combinatorics.ContactSix.low_orient
assert_kernel_only TetraStereo.Combinatorics.ContactSix.low_signed
assert_kernel_only TetraStereo.Combinatorics.ContactSix.high_signed
assert_kernel_only TetraStereo.Combinatorics.ContactSix.six_orientation

end TetraStereo.Combinatorics.ContactSix

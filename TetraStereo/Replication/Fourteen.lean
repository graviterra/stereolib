import TetraStereo.Replication.Descent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A sharp four-probe construction

A fixed list of sixteen count vectors is the set of integral points of
a polytope given here by fifteen inequalities. Fourteen integer gains
give the private contacts. The signed descent theorem applied to this
list bounds every coordinate of every strict win from below. An
integral shear therefore prescribes infinitely many exit times.
-/
namespace Replication.Fourteen
open Replication.Descent
abbrev P := Fin 4 → ℤ

def row (a b c d : ℤ) : P := ![a, b, c, d]

def digits : Fin 16 → P :=
  ![row 7 4 2 6, row 8 5 2 7, row 10 7 3 9, row 10 7 3 8,
    row 6 4 1 5, row 10 6 3 8, row 8 5 2 6, row 9 6 2 7,
    row 7 5 2 6, row 9 6 3 8, row 11 6 3 9, row 11 7 2 9,
    row 11 7 3 8, row 6 4 2 5, row 11 7 3 9, row 0 0 0 0]

def contacts (i : Fin 14) : P := digits (i.castLE (by decide))
def q : P := digits 14
def D : Set P := Set.range digits

def gain : Fin 14 → P :=
  ![row 2 3 (-1) (-4), row 5 2 3 (-8), row 4 (-1) 1 (-4),
    row 1 (-4) (-2) 3, row 0 (-1) 4 0, row (-4) 5 (-10) 5,
    row (-13) 8 8 8, row 0 (-8) 3 6, row 4 (-6) 1 0,
    row 3 1 (-3) (-3), row (-3) 4 0 1, row (-10) 7 8 5,
    row (-1) (-1) (-2) 3, row 0 0 (-5) 2]

def panel : Fin 15 → P :=
  ![row (-1) 0 1 1, row 1 0 0 (-1), row (-1) 1 (-1) 1, row 0 1 1 (-1),
    row 1 0 (-1) (-1), row (-1) 0 0 1, row 1 (-1) 1 (-1), row 0 (-1) (-1) 1,
    row 1 1 1 1, row (-3) 0 (-2) 4, row (-1) 3 (-1) (-1),
    row (-2) (-1) 0 3, row (-1) 2 4 (-2), row 1 (-1) 4 (-2), row 9 (-6) (-6) (-5)]

def cap : Fin 15 → ℤ := ![2,3,3,2, 0,0,0,0, 30,0,0,0,0,0,0]

def dot (r x : P) := r 0 * x 0 + r 1 * x 1 + r 2 * x 2 + r 3 * x 3

theorem val4 (r x : P) : value r x = dot r x := by
  simp only [value, dot, Fin.sum_univ_succ]
  simp [add_assoc]

set_option maxHeartbeats 1000000 in
lemma digits_ok : ∀ i j, dot (panel j) (digits i) ≤ cap j := by decide

set_option maxHeartbeats 1000000 in
theorem signs : ∀ i j, dot (gain i) (digits j) =
    0 ∧ (i.val = j.val ∨ j.val = 15) ∨
    0 < dot (gain i) (digits j) ∧ i.val ≠ j.val ∧ j.val ≠ 15 := by decide

set_option maxHeartbeats 1000000 in
lemma parities : ∀ a b c d : Fin 2, ∃ i : Fin 16, ∀ j,
    row (↑a.val) (↑b.val) (↑c.val) (↑d.val) j = digits i j % 2 := by decide

def forward (a b c u : ℤ) : P :=
  row (2*a+4*b+c-u) (a+2*b+c) (a+b) (2*a+3*b+c-u)

def keep (a b c u : ℤ) : Prop :=
  6*a+10*b+3*c-2*u ≤ 30 ∧ 0 ≤ 2*b-c+u ∧ 0 ≤ 2*a+2*b-c-2*u ∧
  0 ≤ -a+b+u ∧ 0 ≤ 2*b+c-3*u ∧ 0 ≤ -a+2*c-u ∧ 0 ≤ 4*a-3*b+2*c+4*u

instance (a b c u : ℤ) : Decidable (keep a b c u) := by unfold keep; infer_instance

set_option maxHeartbeats 2000000 in
lemma box : ∀ (a : Fin 3) (b c : Fin 4) (u : Fin 3),
    keep a.val b.val c.val u.val →
    ∃ i : Fin 16, ∀ j, digits i j = forward a.val b.val c.val u.val j := by decide

#print axioms signs
#print axioms box

def rem2 (x : ℤ) : Fin 2 := ⟨(x % 2).toNat, by omega⟩

theorem covered : Covers D := by
  intro x
  obtain ⟨i, hi⟩ := parities (rem2 (x 0)) (rem2 (x 1)) (rem2 (x 2)) (rem2 (x 3))
  refine ⟨digits i, ⟨i,rfl⟩, fun j => ?_⟩
  rw [← hi j]
  fin_cases j <;> simp [rem2, row] <;> omega

lemma classify (x : P) (h : ∀ j, value (panel j) x ≤ cap j) : x ∈ D := by
  let a := -x 0 + x 2 + x 3
  let b := x 0 - x 3
  let c := -x 0 + x 1 - x 2 + x 3
  let u := x 1 + x 2 - x 3
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  have h12 := h 12
  have h13 := h 13
  have h14 := h 14
  simp [val4, dot, panel, row, cap] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have bound : 0 ≤ a ∧ a < 3 ∧ 0 ≤ b ∧ b < 4 ∧ 0 ≤ c ∧ c < 4 ∧ 0 ≤ u ∧ u < 3 := by
    dsimp [a,b,c,u]
    omega
  have good : keep a b c u := by
    unfold keep
    dsimp [a,b,c,u]
    omega
  have za : (a.toNat : ℤ) = a := by omega
  have zb : (b.toNat : ℤ) = b := by omega
  have zc : (c.toNat : ℤ) = c := by omega
  have zu : (u.toNat : ℤ) = u := by omega
  have k := box ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩ ⟨c.toNat, by omega⟩ ⟨u.toNat, by omega⟩
  rw [za, zb, zc, zu] at k
  obtain ⟨i, hi⟩ := k good
  refine ⟨i, funext fun j => ?_⟩
  rw [hi]
  fin_cases j <;> simp [forward, row, a,b,c,u] <;> ring

theorem cut_exact : Cuts D panel cap := by
  intro x
  constructor
  · rintro ⟨i,rfl⟩ j
    rw [val4]
    exact digits_ok i j
  · exact classify x

#print axioms cut_exact
#print axioms covered

lemma all_weak : ∀ x ∈ D, ∀ i, 0 ≤ value (gain i) x := by
  rintro _ ⟨j,rfl⟩ i
  rw [val4]
  rcases signs i j with ⟨e, _⟩ | ⟨e, _⟩ <;> omega

lemma only_q : ∀ x ∈ D, Strict gain x → x = q := by
  rintro _ ⟨j,rfl⟩ win
  by_cases small : j.val < 14
  · let i : Fin 14 := ⟨j.val, small⟩
    have pos := win i
    rw [val4] at pos
    rcases signs i j with ⟨e, _⟩ | ⟨_, ne, _⟩
    · omega
    · exact False.elim (ne rfl)
  have pos := win 0
  rw [val4] at pos
  rcases signs 0 j with ⟨e, _⟩ | ⟨_, _, ne⟩
  · omega
  · have hj : j = 14 := by omega
    exact congrArg digits hj

lemma win_q : Strict gain q := by
  intro i
  rw [val4]
  have test : ∀ j, 0 < dot (gain j) q := by decide
  exact test i

lemma private_signs (i j : Fin 14) :
    (i = j → value (gain i) (contacts j) = 0) ∧
    (i ≠ j → 0 < value (gain i) (contacts j)) := by
  rw [val4]
  have test : ∀ i j, (i = j → dot (gain i) (contacts j) = 0) ∧
      (i ≠ j → 0 < dot (gain i) (contacts j)) := by decide
  exact test i j

def axis (j : Fin 4) : P := fun k => if k = j then 1 else 0

lemma read_axis (j : Fin 4) (x : P) : value (axis j) x = x j := by
  simp [value, axis]

/-- Every strictly winning count vector dominates q in every coordinate. -/
theorem coordinate_minimum {x : P} (win : Strict gain x) : ∀ j, q j ≤ x j := by
  have path := endpoint covered cut_exact all_weak only_q win
  have check : ∀ i j, digits i j ≤ q j := by decide
  intro j
  have e := path.minimum (axis j) (by
    rintro _ ⟨i,rfl⟩
    simpa only [read_axis] using check i j)
  simpa only [read_axis] using e

#print axioms coordinate_minimum

def ones : P := row 1 1 1 1
def len (x : P) := value ones x

lemma length4 (x : P) : len x = x 0 + x 1 + x 2 + x 3 := by
  simp [len, val4, dot, ones, row]

variable (a b c : ℕ)

def tilt (x : P) : ℤ := a * x 0 + b * x 1 + c * x 2

def move (x : P) : P := row (x 0) (x 1) (x 2) (x 3 + tilt a b c x)
def back (x : P) : P := row (x 0) (x 1) (x 2) (x 3 - tilt a b c x)
def shifted (g : P) : P :=
  row (g 0 - a * g 3) (g 1 - b * g 3) (g 2 - c * g 3) (g 3)

lemma shift_eq (g x : P) :
    value (shifted a b c g) x = value g (back a b c x) := by
  simp [val4, dot, shifted, back, row, tilt]
  ring

lemma back_move (x : P) : back a b c (move a b c x) = x := by
  funext j
  fin_cases j <;> simp [back, move, row, tilt]

lemma move_back (x : P) : move a b c (back a b c x) = x := by
  funext j
  fin_cases j <;> simp [back, move, row, tilt]

lemma tilt_mono {x y : P} (h : ∀ j, x j ≤ y j) :
    tilt a b c x ≤ tilt a b c y := by
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h 0) (Int.natCast_nonneg _))
    (mul_le_mul_of_nonneg_left (h 1) (Int.natCast_nonneg _)))
    (mul_le_mul_of_nonneg_left (h 2) (Int.natCast_nonneg _))

lemma move_mono {x y : P} (h : ∀ j, x j ≤ y j) :
    ∀ j, move a b c x j ≤ move a b c y j := by
  intro j
  fin_cases j
  · exact h 0
  · exact h 1
  · exact h 2
  · exact add_le_add (h 3) (tilt_mono a b c h)

lemma move_pos {x : P} (pos : ∀ j, 0 < x j) :
    ∀ j, 0 < move a b c x j := by
  have aux := tilt_mono a b c (x := fun _ => 0) (y := x) (fun j => (pos j).le)
  have nn : 0 ≤ tilt a b c x := by simpa [tilt] using aux
  intro j
  fin_cases j
  · exact pos 0
  · exact pos 1
  · exact pos 2
  · exact add_pos_of_pos_of_nonneg (pos 3) nn

def T : ℤ := 30 + 11 * (a : ℤ) + 7 * b + 3 * c

lemma cost_q : len (move a b c q) = T a b c := by
  change len (move a b c (row 11 7 3 9)) = _
  simp [length4, move, row, tilt, T]
  ring

lemma cost_private (i : Fin 14) :
    (∀ j, 0 < move a b c (contacts i) j) ∧
    0 < len (move a b c (contacts i)) ∧ len (move a b c (contacts i)) < T a b c := by
  have ok : ∀ i, (∀ j, 0 < contacts i j) ∧ (∀ j, contacts i j ≤ q j) ∧
      dot ones (contacts i) < dot ones q := by decide
  have pos := move_pos a b c (ok i).1
  refine ⟨pos, ?_, ?_⟩
  · rw [length4]
    exact add_pos (add_pos (add_pos (pos 0) (pos 1)) (pos 2)) (pos 3)
  · rw [← cost_q]
    have le := tilt_mono a b c (ok i).2.1
    have lt : len (contacts i) < len q := by simpa only [len, val4] using (ok i).2.2
    simp only [length4] at lt ⊢
    simp [move, row]
    omega

def priority (i : Fin 14) : ℤ := i.val + 1
def mult : ℤ := 14 * T a b c + 1
def score (i : Fin 14) : P := adjust (mult a b c) (shifted a b c (gain i)) ones (priority i)

lemma interval (i : Fin 14) {x : P} (p : 0 < len x) (le : len x ≤ T a b c) :
    0 < priority i * value ones x ∧ priority i * value ones x < mult a b c := by
  change 0 < priority i * len x ∧ priority i * len x < mult a b c
  have ip : 0 < priority i := by unfold priority; omega
  have il : priority i ≤ 14 := by unfold priority; omega
  have aux := mul_le_mul_of_nonneg_right il p.le
  exact ⟨mul_pos ip p, by unfold mult; omega⟩

lemma comparison (i : Fin 14) {x : P} (p : 0 < len x) (le : len x ≤ T a b c) :
    (0 < value (gain i) (back a b c x) → 0 < value (score a b c i) x) ∧
    (value (gain i) (back a b c x) ≤ 0 → value (score a b c i) x < 0) := by
  have ok := interval a b c i p le
  have scale : 0 < mult a b c := by unfold mult; omega
  rw [← shift_eq]
  exact strictify scale ok.1 ok.2

/-- Fourteen rivals with positive physical private counts, strict
private comparisons, no pairwise ties on any nonempty affordable
word, and a unique first win at length 30 + 11a + 7b + 3c. -/
theorem fourteen :
    let G := score a b c
    let W := move a b c q
    let V := fun i => move a b c (contacts i)
    (∀ j, 0 < W j) ∧ len W = T a b c ∧ Strict G W ∧
    (∀ i, (∀ j, 0 < V i j) ∧ 0 < len (V i) ∧ len (V i) < T a b c ∧
      value (G i) (V i) < 0 ∧ ∀ j, j ≠ i → 0 < value (G j) (V i)) ∧
    (∀ x, 0 < len x → len x ≤ T a b c →
      (∀ i, value (G i) x ≠ 0) ∧ Function.Injective (fun i => value (G i) x) ∧
      ((∀ i, 0 ≤ value (G i) x) → x = W)) := by
  dsimp only
  have tp : 0 < T a b c := by unfold T; omega
  have length := cost_q a b c
  have pos : 0 < len (move a b c q) := tp.trans_eq length.symm
  refine ⟨move_pos a b c (by decide), length, ?_, ?_, ?_⟩
  · intro i
    apply (comparison a b c i pos length.le).1
    rw [back_move]
    exact win_q i
  · intro i
    obtain ⟨hp, low, lt⟩ := cost_private a b c i
    refine ⟨hp, low, lt, (comparison a b c i low lt.le).2 ?_, fun j ne =>
      (comparison a b c j low lt.le).1 ?_⟩
    · rw [back_move]
      exact ((private_signs i i).1 rfl).le
    · rw [back_move]
      exact (private_signs j i).2 ne
  · intro x hx le
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have h := comparison a b c i hx le
      rcases lt_or_ge 0 (value (gain i) (back a b c x)) with lt | ge
      · exact (h.1 lt).ne'
      · exact (h.2 ge).ne
    · intro i j eq
      by_contra ne
      have pi := interval a b c i hx le
      have pj := interval a b c j hx le
      have nj : priority i ≠ priority j := by unfold priority; omega
      exact distinct (by omega) hx pi.1.le pi.2 pj.1.le pj.2 nj eq
    · intro ok
      have win : Strict gain (back a b c x) := by
        intro i
        exact lt_of_not_ge fun h => (ok i).not_gt ((comparison a b c i hx le).2 h)
      have bound := move_mono a b c (coordinate_minimum win)
      rw [move_back] at bound
      have hlen : len x ≤ len (move a b c q) := le.trans_eq length.symm
      rw [length4, length4] at hlen
      have b0 := bound 0
      have b1 := bound 1
      have b2 := bound 2
      have b3 := bound 3
      funext j
      fin_cases j <;> simp <;> omega

#print axioms fourteen

end Replication.Fourteen

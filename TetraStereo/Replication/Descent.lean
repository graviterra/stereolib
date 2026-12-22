import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Basic

/-!
# Parity descent for complete sets of lattice representatives

An integral half-space description need only be exact on lattice points.
Representatives covering all parities and satisfying the inequalities
bring any strict integral solution to a strict solution among the
representatives. The trace gives a simultaneous bound for every linear
cost and uniqueness at the first winning cost. The starting vector can
have signed coordinates. No dimension or cost bound is required.
-/
namespace Replication.Descent
open Finset

variable {J K I : Type*} [Fintype J] [Fintype K]

def value (c x : J → ℤ) : ℤ := ∑ j, c j * x j

def Half (y x p : J → ℤ) : Prop := ∀ j, y j + y j = x j + p j

lemma twice {c x p y : J → ℤ} (h : Half y x p) :
    value c y + value c y = value c x + value c p := by
  unfold value
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [← mul_add, ← mul_add, h j]

def Covers (D : Set (J → ℤ)) : Prop :=
  ∀ x : J → ℤ, ∃ p ∈ D, ∀ j, x j % 2 = p j % 2

omit [Fintype J] in
lemma half_exists {D : Set (J → ℤ)} (cover : Covers D) (x : J → ℤ) :
    ∃ p ∈ D, ∃ y, Half y x p := by
  obtain ⟨p, hp, eq⟩ := cover x
  refine ⟨p, hp, fun j => (x j + p j) / 2, fun j => ?_⟩
  have := eq j
  dsimp
  omega

def Cuts (D : Set (J → ℤ)) (a : K → J → ℤ) (b : K → ℤ) : Prop :=
  ∀ x, x ∈ D ↔ ∀ k, value (a k) x ≤ b k

def gap (a : K → J → ℤ) (b : K → ℤ) (x : J → ℤ) : ℕ :=
  ∑ k, (value (a k) x - b k).toNat

variable {D : Set (J → ℤ)} {a : K → J → ℤ} {b : K → ℤ} {p x y q : J → ℤ}

lemma gap_decreases (cuts : Cuts D a b) (out : x ∉ D) (hp : p ∈ D)
    (mid : Half y x p) : gap a b y < gap a b x := by
  have bad : ¬ ∀ k, value (a k) x ≤ b k := mt (cuts x).mpr out
  obtain ⟨k, fail⟩ := not_forall.mp bad
  unfold gap
  apply sum_lt_sum
  · intro j _
    have side := (cuts p).mp hp j
    have := twice (c := a j) mid
    omega
  · refine ⟨k, mem_univ _, ?_⟩
    have side := (cuts p).mp hp k
    have := twice (c := a k) mid
    omega

/-- A finite sequence of parity midpoints leading from x to q. -/
inductive Trace (D : Set (J → ℤ)) (q : J → ℤ) : (J → ℤ) → Prop where
  | stop : Trace D q q
  | step {x p y : J → ℤ} (hp : p ∈ D) (mid : Half y x p)
      (rest : Trace D q y) : Trace D q x

def Strict (g : I → J → ℤ) (x : J → ℤ) : Prop := ∀ i, 0 < value (g i) x

/-- Signed parity descent. Each step at a nonrepresentative strictly
decreases the sum of the positive integral cut violations. -/
theorem descend {x : J → ℤ} {g : I → J → ℤ}
    (cover : Covers D) (cuts : Cuts D a b)
    (weak : ∀ p ∈ D, ∀ i, 0 ≤ value (g i) p) (win : Strict g x) :
    ∃ q ∈ D, Strict g q ∧ Trace D q x := by
  by_cases mem : x ∈ D
  · exact ⟨x, mem, win, Trace.stop⟩
  obtain ⟨p, hp, y, mid⟩ := half_exists cover x
  have less := gap_decreases cuts mem hp mid
  have good : Strict g y := by
    intro i
    have left := win i
    have right := weak p hp i
    have eq := twice (c := g i) mid
    omega
  obtain ⟨z, hz, ok, path⟩ := descend cover cuts weak good
  exact ⟨z, hz, ok, Trace.step hp mid path⟩
termination_by gap a b x

/-- A cost maximized on the representatives at the endpoint is
minimized there along the entire trace. -/
theorem Trace.minimum (path : Trace D q x) (c : J → ℤ)
    (maximal : ∀ p ∈ D, value c p ≤ value c q) : value c q ≤ value c x := by
  induction path with
  | stop => exact le_rfl
  | @step x p y hp mid _ ih =>
    have h := maximal p hp
    have eq := twice (c := c) mid
    omega

theorem Trace.unique (path : Trace D q x) (c : J → ℤ)
    (maximal : ∀ p ∈ D, p ≠ q → value c p < value c q)
    (afford : value c x ≤ value c q) : x = q := by
  have le : ∀ p ∈ D, value c p ≤ value c q := by
    intro p hp
    by_cases e : p = q
    · exact le_of_eq (congrArg (value c) e)
    · exact (maximal p hp e).le
  induction path with
  | stop => rfl
  | @step x p y hp mid tail ih =>
    have bound := tail.minimum c le
    have eq := twice (c := c) mid
    have ep : p = q := by
      by_contra ne
      have := maximal p hp ne
      omega
    subst p
    have ey := ih (by omega)
    subst y
    funext j
    have := mid j
    omega

#print axioms descend
#print axioms Trace.minimum
#print axioms Trace.unique

variable {g : I → J → ℤ}

/-- The strict endpoint, if unique on D, determines a trace from every strict win. -/
theorem endpoint (cover : Covers D) (cuts : Cuts D a b)
    (weak : ∀ p ∈ D, ∀ i, 0 ≤ value (g i) p)
    (only : ∀ p ∈ D, Strict g p → p = q)
    (win : Strict g x) : Trace D q x := by
  obtain ⟨z, hz, good, path⟩ := descend cover cuts weak win
  exact (only z hz good) ▸ path

/-- A unique strict endpoint maximizing the cost beats every other
strictly winning signed lattice vector on cost. -/
theorem firstWin (cover : Covers D) (cuts : Cuts D a b)
    (weak : ∀ p ∈ D, ∀ i, 0 ≤ value (g i) p)
    (only : ∀ p ∈ D, Strict g p → p = q)
    (top : Strict g q) {c : J → ℤ}
    (maximal : ∀ p ∈ D, p ≠ q → value c p < value c q)
    (afford : value c x ≤ value c q) : Strict g x ↔ x = q := by
  refine ⟨fun win => ?_, fun eq => eq.symm ▸ top⟩
  exact (endpoint cover cuts weak only win).unique c maximal afford

/-! Integer priorities remove all ties at once on a finite cost interval. -/

def adjust (L : ℤ) (g c : J → ℤ) (u : ℤ) : J → ℤ :=
  fun j => L * g j - u * c j

lemma value_adjust (L : ℤ) (g c x : J → ℤ) (u : ℤ) :
    value (adjust L g c u) x = L * value g x - u * value c x := by
  unfold value adjust
  simp only [sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

variable {f h c : J → ℤ} {u v L : ℤ}

theorem strictify (scale : 0 < L) (weight : 0 < u * value c x)
    (small : u * value c x < L) :
    (0 < value h x → 0 < value (adjust L h c u) x) ∧
    (value h x ≤ 0 → value (adjust L h c u) x < 0) := by
  rw [value_adjust]
  constructor
  · intro good
    have aux := mul_le_mul_of_nonneg_left (show 1 ≤ value h x by omega) scale.le
    rw [mul_one] at aux
    omega
  · intro bad
    have aux := mul_nonpos_of_nonneg_of_nonpos scale.le bad
    omega

/-- Two different priorities give a strict order even for equal old scores. -/
theorem distinct (scale : 0 < L) (pos : 0 < value c x)
    (left : 0 ≤ u * value c x) (lt : u * value c x < L)
    (right : 0 ≤ v * value c x) (rt : v * value c x < L) (ne : u ≠ v) :
    value (adjust L f c u) x ≠ value (adjust L h c v) x := by
  rw [value_adjust, value_adjust]
  intro eq
  rcases lt_trichotomy (value f x) (value h x) with l | e | r
  · have aux := mul_le_mul_of_nonneg_left (show value f x + 1 ≤ value h x by omega) scale.le
    rw [mul_add, mul_one] at aux
    omega
  · rw [e] at eq
    have same : u * value c x = v * value c x := by omega
    exact ne (mul_right_cancel₀ pos.ne' same)
  · have aux := mul_le_mul_of_nonneg_left (show value h x + 1 ≤ value f x by omega) scale.le
    rw [mul_add, mul_one] at aux
    omega

#print axioms endpoint
#print axioms firstWin
#print axioms strictify
#print axioms distinct

/-- With the private cuts shifted by positive priorities, a weak
win of positive cost up to the specified exit is precisely the exit.
Every comparison there is strict. -/
theorem adjusted_exit (cover : Covers D) (cuts : Cuts D a b)
    (weak : ∀ p ∈ D, ∀ i, 0 ≤ value (g i) p)
    (only : ∀ p ∈ D, Strict g p → p = q)
    (top : Strict g q)
    (maximal : ∀ p ∈ D, p ≠ q → value c p < value c q)
    (afford : value c x ≤ value c q)
    {w : I → ℤ} (scale : 0 < L)
    (good : ∀ i, 0 < w i * value c x ∧ w i * value c x < L) :
    (∀ i, 0 ≤ value (adjust L (g i) c (w i)) x) ↔
      x = q ∧ ∀ i, 0 < value (adjust L (g i) c (w i)) x := by
  constructor
  · intro ok
    have old : Strict g x := by
      intro i
      exact lt_of_not_ge fun nonpos => (ok i).not_gt
        ((strictify scale (good i).1 (good i).2).2 nonpos)
    exact ⟨(firstWin cover cuts weak only top maximal afford).mp old,
      fun i => (strictify scale (good i).1 (good i).2).1 (old i)⟩
  · exact fun h i => (h.2 i).le

#print axioms adjusted_exit

end Replication.Descent

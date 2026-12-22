import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A fixed panel for recovering two separated score profiles

Rows are nonnegative count vectors. The diagonal queries are kept at the
same length as the off-diagonal queries for the error analysis.
-/
noncomputable section
namespace Replication.PairPanel
open Finset

variable {I J : Type*} {x y u v : I → ℝ} {g B ε r k : ℝ}

def Leads (g : ℝ) (x y : I → ℝ) : Prop := ∃ i, y i + g ≤ x i

structure Separated (g B : ℝ) (x y : I → ℝ) : Prop where
  boxX : ∀ i, 0 ≤ x i ∧ x i ≤ B
  boxY : ∀ i, 0 ≤ y i ∧ y i ≤ B
  left : Leads g x y
  right : Leads g y x

theorem Separated.swap (h : Separated g B x y) : Separated g B y x :=
  ⟨h.boxY, h.boxX, h.right, h.left⟩

def Below (r : ℝ) (x y : I → ℝ) : Prop := ∀ i, x i ≤ y i + r

def Close (r : ℝ) (x y : I → ℝ) : Prop := Below r x y ∧ Below r y x

def answer (k : ℝ) (x y : I → ℝ) (i j : I) : ℝ :=
  max (k * x i + x j) (k * y i + y j)

/-- One strongly winning coordinate exposes the entire profile in its row. -/
theorem row (h : Separated g B x y) (hk : 0 ≤ k) (hB : B ≤ k * g)
    {i : I} (hi : y i + g ≤ x i) (j : I) :
    answer k x y i j = k * x i + x j := by
  apply max_eq_left
  linarith [mul_le_mul_of_nonneg_left hi hk, (h.boxX j).1, (h.boxY j).2]

/-- From one true row we get a simultaneous upper bound for *one*
competing profile, regardless of how the individual maximizers vary. -/
theorem row_bound (h : Separated g B x y)
    (hk : 0 ≤ k) (hB : B ≤ k * g)
    (hr : ε + k * (ε / (k+1)) ≤ r)
    (data : ∀ i j, |answer k x y i j - answer k u v i j| ≤ ε) :
    Below r u x ∨ Below r v x := by
  obtain ⟨i, hi⟩ := h.left
  have diag := (abs_le.mp (data i i)).2
  rw [row h hk hB hi] at diag
  have small (z : I → ℝ) (hz : answer k u v i i = k * z i + z i)
      (le : ∀ j, k * z i + z j ≤ answer k u v i j) : Below r z x := by
    rw [hz] at diag
    have a : x i - z i ≤ ε / (k+1) := by
      apply (le_div_iff₀ (by linarith : 0 < k+1)).2
      linarith
    intro j
    have b := (abs_le.mp (data i j)).1
    rw [row h hk hB hi] at b
    linarith [mul_le_mul_of_nonneg_left a hk, le j]
  rcases le_total (k * u i + u i) (k * v i + v i) with hv | hu
  · exact Or.inr (small v (max_eq_right hv) (fun _ => le_max_right _ _))
  · exact Or.inl (small u (max_eq_left hu) (fun _ => le_max_left _ _))

theorem no_chain (h : Leads g x y) (hr : 2 * r < g)
    (a : Below r x u) (b : Below r u y) : False := by
  obtain ⟨i, hi⟩ := h
  linarith [a i, b i]

/-- A single permutation aligns all coordinates. Errors are on *totals*. -/
theorem stable (h : Separated g B x y) (h' : Separated g B u v)
    (hk : 0 ≤ k) (hB : B ≤ k * g)
    (hr : ε + k * (ε / (k+1)) ≤ r) (sep : 2 * r < g)
    (data : ∀ i j, |answer k x y i j - answer k u v i j| ≤ ε) :
    (Close r x u ∧ Close r y v) ∨ (Close r x v ∧ Close r y u) := by
  have a := row_bound h hk hB hr data
  have b := row_bound h.swap hk hB hr (u := u) (v := v) (by
    intro i j
    simpa only [answer, max_comm] using data i j)
  have c := row_bound h' hk hB hr (u := x) (v := y) (by
    intro i j
    rw [abs_sub_comm]
    exact data i j)
  have d := row_bound h'.swap hk hB hr (u := x) (v := y) (by
    intro i j
    rw [abs_sub_comm]
    simpa only [answer, max_comm] using data i j)
  rcases a with a | a
  · have cu := c.resolve_right fun t => no_chain h.right sep t a
    have bv := b.resolve_left fun t => no_chain h.left sep cu t
    have dv := d.resolve_left fun t => no_chain h.left sep t bv
    exact Or.inl ⟨⟨cu, a⟩, dv, bv⟩
  · have dv := d.resolve_right fun t => no_chain h.right sep t a
    have bu := b.resolve_right fun t => no_chain h.left sep dv t
    have cu := c.resolve_left fun t => no_chain h.left sep t bu
    exact Or.inr ⟨⟨dv, a⟩, cu, bu⟩

variable [Fintype I]

def score (p x : I → ℝ) : ℝ := ∑ i, p i * x i

def observe (p x y : I → ℝ) : ℝ := max (score p x) (score p y)

def Identifies (g B : ℝ) (P : J → I → ℝ) : Prop :=
  ∀ x y u v, Separated g B x y → Separated g B u v →
    (∀ t, observe (P t) x y = observe (P t) u v) →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u)

variable [DecidableEq I]

def word (n : ℕ) (ij : I × I) (l : I) : ℕ :=
  (if ij.1 = l then n else 0) + (if ij.2 = l then 1 else 0)

def panel (n : ℕ) (ij : I × I) (l : I) : ℝ := word n ij l

theorem word_cost (n : ℕ) (ij : I × I) : ∑ l, word n ij l = n+1 := by
  simp [word, sum_add_distrib, sum_ite_eq]

theorem panel_score (n : ℕ) (ij : I × I) (x : I → ℝ) :
    score (panel n ij) x = (n : ℝ) * x ij.1 + x ij.2 := by
  simp [score, panel, word, add_mul, ite_mul, sum_add_distrib, sum_ite_eq]

theorem panel_answer (n : ℕ) (i j : I) (x y : I → ℝ) :
    observe (panel n (i,j)) x y = answer n x y i j := by
  simp [observe, panel_score, answer]

omit [Fintype I] [DecidableEq I] in
theorem close_zero (h : Close 0 x y) : x = y := by
  funext i
  exact le_antisymm (by simpa using h.1 i) (by simpa using h.2 i)

/-- Exactly one integer word per ordered pair, all of length n+1. -/
theorem sufficient (n : ℕ) (hg : 0 < g) (hB : B ≤ (n : ℝ) * g) :
    Identifies g B (panel (I := I) n) := by
  intro x y u v h h' eq
  have data (i j : I) : |answer n x y i j - answer n u v i j| ≤ 0 := by
    rw [← panel_answer, ← panel_answer, eq]
    simp
  rcases stable h h' (Nat.cast_nonneg n) hB (r := 0) (by simp) (by simpa using hg) data with a | a
  · exact Or.inl ⟨close_zero a.1, close_zero a.2⟩
  · exact Or.inr ⟨close_zero a.1, close_zero a.2⟩

#print axioms row
#print axioms stable
#print axioms word_cost
#print axioms panel_answer
#print axioms sufficient
end Replication.PairPanel

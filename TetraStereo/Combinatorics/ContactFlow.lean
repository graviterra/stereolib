import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Basic
import TetraStereo.Combinatorics.ContactEuler

/-! # Orientations with prescribed integer imbalance

A list of undirected edges, including loops and repeated edges, admits an
orientation with imbalance f exactly when each demand has degree parity and
the absolute demand of every vertex set is bounded by its edge cut.

For sufficiency remove one edge. Each forbidden direction would require
a tight cut oriented against it, by parity. Two such cuts would separate
the endpoints in opposite ways, giving strict cut submodularity and a
contradiction. This leaves a feasible direction for the induction.
-/

namespace TetraStereo.Combinatorics.ContactFlow

open Finset ContactEuler

variable {V : Type*} [DecidableEq V]

/-- A crossing edge contributes one regardless of direction. -/
def crosses (e : V × V) (S : Finset V) : ℤ :=
  if e.1 ∈ S then (if e.2 ∈ S then 0 else 1) else (if e.2 ∈ S then 1 else 0)

def cut : List (V × V) → Finset V → ℤ
  | [], _ => 0
  | e :: es, S => crosses e S + cut es S

def DegreeParity (es : List (V × V)) (f : V → ℤ) : Prop :=
  ∀ v, f v % 2 = (degree es v : ℤ) % 2

def Upper (es : List (V × V)) (f : V → ℤ) : Prop :=
  ∀ S : Finset V, (∑ v ∈ S, f v) ≤ cut es S

def residual (f : V → ℤ) (e : V × V) (s : ℤ) (v : V) : ℤ :=
  f v - s * incidence e v

def flux (e : V × V) (S : Finset V) : ℤ :=
  (if e.1 ∈ S then 1 else 0) - (if e.2 ∈ S then 1 else 0)

private theorem edge_cases (e : V × V) (S : Finset V) :
    (crosses e S = 0 ∧ flux e S = 0) ∨
    (crosses e S = 1 ∧ flux e S = 1 ∧ e.1 ∈ S ∧ e.2 ∉ S) ∨
    (crosses e S = 1 ∧ flux e S = -1 ∧ e.1 ∉ S ∧ e.2 ∈ S) := by
  by_cases a : e.1 ∈ S <;> by_cases b : e.2 ∈ S <;> simp [crosses, flux, a, b]

private theorem residual_sum (f : V → ℤ) (e : V × V) (s : ℤ) (S : Finset V) :
    (∑ v ∈ S, residual f e s v) = (∑ v ∈ S, f v) - s * flux e S := by
  simp only [residual, sum_sub_distrib, ← mul_sum, incidence, unit, flux]
  simp

variable {es : List (V × V)} {e : V × V} {f : V → ℤ}

private theorem residual_parity (parity : DegreeParity (e :: es) f) {s : ℤ} (hs : Sign s) :
    DegreeParity es (residual f e s) := by
  intro v
  have h := parity v
  rw [degree] at h
  rw [residual, incidence]
  rcases hs with rfl | rfl <;> omega

/-- Vertex parity propagates to all cuts. -/
theorem cut_parity (parity : DegreeParity es f) (S : Finset V) :
    (∑ v ∈ S, f v) % 2 = cut es S % 2 := by
  induction es generalizing f with
  | nil =>
    rw [cut]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S fresh ih =>
      have h := parity v
      rw [degree] at h
      rw [sum_insert fresh]
      omega
  | cons e es ih =>
    have h := ih (residual_parity parity (Or.inl rfl : Sign 1))
    rw [residual_sum, one_mul] at h
    rw [cut]
    rcases edge_cases e S with h0 | h1 | h2 <;> omega

/-- Submodularity applies to the remaining edges even if they include loops. -/
theorem cut_submodular (es : List (V × V)) (S T : Finset V) :
    cut es (S ∪ T) + cut es (S ∩ T) ≤ cut es S + cut es T := by
  induction es with
  | nil => simp [cut]
  | cons e es ih =>
    have one : crosses e (S ∪ T) + crosses e (S ∩ T) ≤ crosses e S + crosses e T := by
      by_cases a : e.1 ∈ S <;> by_cases b : e.2 ∈ S <;>
        by_cases c : e.1 ∈ T <;> by_cases d : e.2 ∈ T <;> simp [crosses, a, b, c, d]
    simp only [cut]
    omega

/-- An edge can always be removed in one of its two directions without
losing the upper inequalities for the remaining demands. -/
theorem feasible_direction (parity : DegreeParity (e :: es) f) (ok : Upper (e :: es) f) :
    ∃ s, Sign s ∧ Upper es (residual f e s) := by
  by_cases yes : Upper es (residual f e 1)
  · exact ⟨1, Or.inl rfl, yes⟩
  refine ⟨-1, Or.inr rfl, ?_⟩
  intro T
  by_contra no
  obtain ⟨S, bad⟩ := not_forall.mp yes
  have forced (U : Finset V) (s : ℤ) (hs : Sign s)
      (fail : ¬(∑ v ∈ U, residual f e s v) ≤ cut es U) :
      (∑ v ∈ U, f v) = cut es U + 1 ∧
        ((s = 1 ∧ e.1 ∉ U ∧ e.2 ∈ U) ∨ (s = -1 ∧ e.1 ∈ U ∧ e.2 ∉ U)) := by
    have p := cut_parity parity U
    have b := ok U
    rw [cut] at b p
    rw [residual_sum] at fail
    rcases hs with rfl | rfl
    · rcases edge_cases e U with h | h | ⟨h, g, a, b⟩
      · omega
      · omega
      · exact ⟨by omega, Or.inl ⟨rfl, a, b⟩⟩
    · rcases edge_cases e U with h | ⟨h, g, a, b⟩ | h
      · omega
      · exact ⟨by omega, Or.inr ⟨rfl, a, b⟩⟩
      · omega
  obtain ⟨tightS, sepS⟩ := forced S 1 (Or.inl rfl) bad
  obtain ⟨tightT, sepT⟩ := forced T (-1) (Or.inr rfl) no
  obtain ⟨_, a, b⟩ := sepS.resolve_right (fun h => (by decide : (1 : ℤ) ≠ -1) h.1)
  obtain ⟨_, c, d⟩ := sepT.resolve_left (fun h => (by decide : (-1 : ℤ) ≠ 1) h.1)
  have u := ok (S ∪ T)
  have i := ok (S ∩ T)
  rw [cut, show crosses e (S ∪ T) = 0 by simp [crosses, b, c], zero_add] at u
  rw [cut, show crosses e (S ∩ T) = 0 by simp [crosses, a, d], zero_add] at i
  have sub := cut_submodular es S T
  have eq : (∑ v ∈ S ∪ T, f v) + (∑ v ∈ S ∩ T, f v) =
      (∑ v ∈ S, f v) + ∑ v ∈ T, f v := sum_union_inter
  omega

/-- Any signed incidence sum satisfies both sides of every cut inequality. -/
theorem cut_necessary (h : Signed es f) (S : Finset V) :
    |∑ v ∈ S, f v| ≤ cut es S := by
  induction es generalizing f with
  | nil =>
    rw [Signed] at h
    simp [h, cut]
  | cons e es ih =>
    obtain ⟨s, hs, g, hg, eq⟩ := h
    have rest := ih hg
    have agree : g = residual f e s := by
      funext v
      rw [residual, eq]
      omega
    rw [agree, residual_sum, abs_le] at rest
    rw [cut, abs_le]
    rcases hs with rfl | rfl <;> rcases edge_cases e S with h | h | h <;> omega

variable [Fintype V]

theorem cut_univ (es : List (V × V)) : cut es univ = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [cut, crosses, ih]

/-- With zero total demand, one-sided inequalities suffice. -/
theorem orient (zero : (∑ v, f v) = 0) (parity : DegreeParity es f)
    (ok : Upper es f) : Signed es f := by
  induction es generalizing f with
  | nil =>
    intro v
    have upper := ok {v}
    have lower := ok (univ.erase v)
    simp [cut] at upper
    rw [cut] at lower
    have add := sum_erase_add (s := univ) f (mem_univ v)
    omega
  | cons e es ih =>
    obtain ⟨s, hs, good⟩ := feasible_direction parity ok
    have total : (∑ v, residual f e s v) = 0 := by
      rw [residual_sum, zero]
      simp [flux]
    refine ⟨s, hs, _, ih total (residual_parity parity hs) good, ?_⟩
    intro v
    unfold residual
    omega

/-- The full cut forces zero total demand, even for disconnected graphs. -/
theorem signed_iff_cuts (es : List (V × V)) (f : V → ℤ) :
    Signed es f ↔ DegreeParity es f ∧ ∀ S : Finset V, |∑ v ∈ S, f v| ≤ cut es S := by
  constructor
  · exact fun h => ⟨signed_parity h, cut_necessary h⟩
  · rintro ⟨parity, bound⟩
    have total := bound univ
    rw [cut_univ, abs_le] at total
    exact orient (by omega) parity (fun S => (abs_le.mp (bound S)).2)

/-- Signs correspond to individual edge occurrences in their original order.
Positive incidence is counted at the first endpoint. -/
theorem orientation_iff (es : List (V × V)) (f : V → ℤ) :
    (∃ signs : List ℤ, signs.length = es.length ∧ (∀ s ∈ signs, Sign s) ∧
      ∀ v, f v = (List.zipWith (fun s e => s * incidence e v) signs es).sum) ↔
      (∀ v, f v % 2 = (degree es v : ℤ) % 2) ∧
      ∀ S : Finset V, |∑ v ∈ S, f v| ≤ cut es S := by
  rw [← signed_iff_list]
  exact signed_iff_cuts es f

assert_kernel_only TetraStereo.Combinatorics.ContactFlow.cut_parity
assert_kernel_only TetraStereo.Combinatorics.ContactFlow.cut_submodular
assert_kernel_only TetraStereo.Combinatorics.ContactFlow.feasible_direction
assert_kernel_only TetraStereo.Combinatorics.ContactFlow.cut_necessary
assert_kernel_only TetraStereo.Combinatorics.ContactFlow.cut_univ
assert_kernel_only TetraStereo.Combinatorics.ContactFlow.orient
assert_kernel_only TetraStereo.Combinatorics.ContactFlow.signed_iff_cuts
assert_kernel_only TetraStereo.Combinatorics.ContactFlow.orientation_iff

end TetraStereo.Combinatorics.ContactFlow

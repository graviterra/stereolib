import Mathlib.Data.Fintype.Pi
import TetraStereo.Combinatorics.ContactExchange
import TetraStereo.Combinatorics.ContactPerfect

/-! # Equality in finite row-failure bounds

When events cover a finite probability space and their upper bounds sum
to one, every bound is attained and each positive-mass point belongs to
exactly one event. A rowwise equality hypothesis then centers the free
coordinates of a basic point by independence. For full signed rows on a
binary cube, the absolute-value failures are pairs of opposite Hamming
balls. Full support turns the probability partition into a perfect code.
-/

namespace TetraStereo.Combinatorics.ContactSaturation

open Finset ContactExchange ContactPerfect
open scoped Classical

variable {Ω I J : Type*}

section Events

variable [Fintype Ω] [Fintype J]

noncomputable def mass (p : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ w, if E w then p w else 0

/-- Equality in the union bound, allowing unequal caps and zero masses. -/
theorem saturation (p : Ω → ℝ) (nonneg : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (E : J → Ω → Prop) (cover : ∀ w, ∃ j, E j w)
    (u : J → ℝ) (budget : ∑ j, u j = 1) (cap : ∀ j, mass p (E j) ≤ u j) :
    (∀ j, mass p (E j) = u j) ∧ ∀ w, 0 < p w → ∃! j, E j w := by
  let a := fun j w => if E j w then p w else 0
  have pos (j : J) (w : Ω) : 0 ≤ a j w := by
    dsimp [a]
    split
    · exact nonneg w
    · exact le_rfl
  have low (w : Ω) (_ : w ∈ univ) : p w ≤ ∑ j, a j w := by
    obtain ⟨j, hit⟩ := cover w
    have h := single_le_sum (f := fun k => a k w) (fun k _ => pos k w) (mem_univ j)
    simpa only [a, if_pos hit] using h
  have swap : (∑ w, ∑ j, a j w) = ∑ j, mass p (E j) := sum_comm
  have high (j : J) (_ : j ∈ univ) := cap j
  have eq : (∑ j, mass p (E j)) = 1 := by
    apply le_antisymm
    · exact (sum_le_sum high).trans_eq budget
    · rw [← swap, ← total]
      exact sum_le_sum low
  refine ⟨fun j => (sum_eq_sum_iff_of_le high).mp (eq.trans budget.symm) j (mem_univ _), ?_⟩
  intro w hw
  have exactSum := (sum_eq_sum_iff_of_le low).mp (total.trans (swap.trans eq).symm)
    w (mem_univ _)
  obtain ⟨j, hj⟩ := cover w
  refine ⟨j, hj, ?_⟩
  intro k hk
  by_contra ne
  have twice : (∑ i ∈ ({k, j} : Finset J), a i w) ≤ ∑ i, a i w :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos i w)
  rw [sum_pair ne, ← exactSum, show a k w = p w from if_pos hk,
    show a j w = p w from if_pos hj] at twice
  linarith

theorem equal_caps [Nonempty J] (p : Ω → ℝ) (nonneg : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (E : J → Ω → Prop) (cover : ∀ w, ∃ j, E j w)
    (cap : ∀ j, mass p (E j) ≤ 1 / Fintype.card J) :
    (∀ j, mass p (E j) = 1 / Fintype.card J) ∧ ∀ w, 0 < p w → ∃! j, E j w := by
  have nz : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  apply saturation p nonneg total E cover (fun _ => 1 / Fintype.card J) _ cap
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ nz]

end Events

section Rows

variable [Fintype I] [DecidableEq I]

/-- Keep exactly the strictly interior coordinates. -/
noncomputable def freePart (x : I → ℝ) : I → ℝ := fun i => if i ∈ free x then x i else 0

def failure (A : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (draw : Ω → I → ℝ) (D : ℝ)
    (j : J) (w : Ω) : Prop := D < |A (draw w) j|

/-- Every free partial row sum vanishes, so the supported kernel vector
must vanish by independence of the free columns. -/
theorem centered_of_rows {A : (I → ℝ) →ₗ[ℝ] (J → ℝ)} {x : I → ℝ}
    (basic : Basic A x) (rows : ∀ j, A (freePart x) j = 0) : Centered x := by
  have zero := basic.independent (freePart x) (funext rows)
    (fun i hi => by simp [freePart, hi])
  intro i hi
  simpa [freePart, hi] using congrFun zero i

variable [Fintype Ω] [Fintype J] [Nonempty J]

/-- The cap and its one-row equality conditions are explicit hypotheses.
The sampler need not put positive mass on every point. -/
theorem row_saturation {A : (I → ℝ) →ₗ[ℝ] (J → ℝ)} {x : I → ℝ} (basic : Basic A x)
    (p : Ω → ℝ) (nonneg : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (draw : Ω → I → ℝ) (D : ℝ) (r : ℕ)
    (cover : ∀ w, ∃ j, failure A draw D j w)
    (cap : ∀ j, mass p (failure A draw D j) ≤ 1 / Fintype.card J)
    (rigid : ∀ j, mass p (failure A draw D j) = 1 / Fintype.card J →
      (free x).card = r ∧ (∀ i ∈ free x, column A i j ≠ 0) ∧ A (freePart x) j = 0) :
    Centered x ∧ (free x).card = r ∧ (∀ j, ∀ i ∈ free x, column A i j ≠ 0) ∧
    (∀ j, mass p (failure A draw D j) = 1 / Fintype.card J) ∧
    ∀ w, 0 < p w → ∃! j, failure A draw D j w := by
  obtain ⟨sat, unique⟩ := equal_caps p nonneg total _ cover cap
  obtain ⟨j⟩ := ‹Nonempty J›
  exact ⟨centered_of_rows basic (fun k => (rigid k (sat k)).2.2),
    (rigid j (sat j)).1, fun k => (rigid k (sat k)).2.1, sat, unique⟩

/-- Apply the rowwise tail hypotheses at every basic point. The probability
law and the sign sampler may depend on that point. Spanning by the chosen
free columns then gives the signed-column classification. -/
theorem classification_of_caps (A : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (r : ℕ) (D : ℝ)
    (tests : ∀ y, Basic A y → ∃ (p : Ω → ℝ) (draw : Ω → I → ℝ),
      (∀ w, 0 ≤ p w) ∧ (∑ w, p w) = 1 ∧ (∀ w, ∃ j, failure A draw D j w) ∧
      (∀ j, mass p (failure A draw D j) ≤ 1 / Fintype.card J) ∧
      ∀ j, mass p (failure A draw D j) = 1 / Fintype.card J →
        (free y).card = r ∧ (∀ i ∈ free y, column A i j ≠ 0) ∧ A (freePart y) j = 0)
    {x : I → ℝ} (basic : Basic A x)
    (spanning : ∀ j, column A j ∈ Submodule.span ℝ (column A '' (free x : Set I))) :
    ∀ j, column A j = 0 ∨ ∃ i ∈ free x,
      column A j = column A i ∨ column A j = -column A i := by
  apply classification r _ basic spanning
  intro y hy
  obtain ⟨p, draw, nonneg, total, cover, cap, rigid⟩ := tests y hy
  obtain ⟨centered, count, _⟩ := row_saturation hy p nonneg total draw D r cover cap rigid
  exact ⟨centered, count⟩

end Rows

section Codes

variable [Fintype I]

def opposite (c : I → Bool) : I → Bool := fun i => !c i

def antipodes (rows : J → I → Bool) : Set (I → Bool) :=
  {c | ∃ j, c = rows j ∨ c = opposite (rows j)}

def bad (D : ℤ) (c y : I → Bool) : Prop :=
  D < |score (fun i => polarity (y i)) c|

theorem opposite_score (c y : I → Bool) :
    score (fun i => polarity (y i)) (opposite c) = -score (fun i => polarity (y i)) c := by
  unfold score
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  unfold opposite polarity
  cases c i <;> simp <;> split <;> simp

/-- A single absolute threshold event is the union of two opposite balls. -/
theorem bad_iff_balls {t : ℕ} {D : ℤ}
    (lo : (Fintype.card I : ℤ) - 2 * t - 2 ≤ D)
    (hi : D < (Fintype.card I : ℤ) - 2 * t) (c y : I → Bool) :
    bad D c y ↔ (diff c y).card ≤ t ∨ (diff (opposite c) y).card ≤ t := by
  have a := unit_score c y
  have b := unit_score (opposite c) y
  rw [opposite_score] at b
  unfold bad
  rw [← not_le, abs_le]
  omega

/-- If two centers have distance at most twice the radius, their balls
share a word obtained by splitting their differing positions in half. -/
private theorem midpoint (c d : I → Bool) (t : ℕ) (near : (diff c d).card ≤ 2 * t) :
    ∃ y, (diff c y).card ≤ t ∧ (diff d y).card ≤ t := by
  let S := diff c d
  obtain ⟨U, sub, size⟩ := exists_subset_card_eq (s := S) (n := S.card / 2) (by omega)
  let y := fun i => if i ∈ U then d i else c i
  have left : diff c y ⊆ U := by
    intro i hi
    by_contra out
    exact mem_diff.mp hi (by simp [y, out])
  have right : diff d y ⊆ S \ U := by
    intro i hi
    have out : i ∉ U := fun h => mem_diff.mp hi (by simp [y, h])
    refine mem_sdiff.mpr ⟨mem_diff.mpr ?_, out⟩
    intro eq
    exact mem_diff.mp hi (by simp [y, out, eq])
  have a := card_le_card left
  have b := card_le_card right
  rw [card_sdiff_of_subset sub] at b
  change S.card ≤ 2 * t at near
  exact ⟨y, by omega, by omega⟩

/-- Opposite centers of a single row cannot both cover a word. -/
private theorem unique_sign (c y : I → Bool) (t : ℕ) (room : 2 * t + 1 ≤ Fintype.card I)
    (h : (diff c y).card ≤ t) (k : (diff (opposite c) y).card ≤ t) : False := by
  have a := unit_score c y
  have b := unit_score (opposite c) y
  rw [opposite_score] at b
  omega

/-- A partition of the binary cube by absolute row failures gives an
antipodal code with covering radius at most t and minimum distance 2t+1. -/
theorem partition_perfect (rows : J → I → Bool) {t : ℕ} {D : ℤ}
    (room : 2 * t + 1 ≤ Fintype.card I)
    (lo : (Fintype.card I : ℤ) - 2 * t - 2 ≤ D)
    (hi : D < (Fintype.card I : ℤ) - 2 * t)
    (partition : ∀ y, ∃! j, bad D (rows j) y) :
    Covers (antipodes rows) t ∧ Separated (antipodes rows) t := by
  constructor
  · intro y
    obtain ⟨j, hit, _⟩ := partition y
    rcases (bad_iff_balls lo hi _ _).mp hit with h | h
    · exact ⟨rows j, ⟨j, Or.inl rfl⟩, h⟩
    · exact ⟨opposite (rows j), ⟨j, Or.inr rfl⟩, h⟩
  · intro c hc d hd ne
    by_contra small
    obtain ⟨y, cy, dy⟩ := midpoint c d t (by omega)
    obtain ⟨i, ci⟩ := hc
    obtain ⟨j, dj⟩ := hd
    have hit (w : I → Bool) (k : J) (rel : w = rows k ∨ w = opposite (rows k))
        (wy : (diff w y).card ≤ t) : bad D (rows k) y := by
      apply (bad_iff_balls lo hi _ _).mpr
      rcases rel with rfl | rfl
      · exact Or.inl wy
      · exact Or.inr wy
    have same := (partition y).unique (hit c i ci cy) (hit d j dj dy)
    subst j
    rcases ci with rfl | rfl <;> rcases dj with rfl | rfl
    · exact ne rfl
    · exact unique_sign _ _ _ room cy dy
    · exact unique_sign _ _ _ room dy cy
    · exact ne rfl

/-- Full support promotes probability-one uniqueness to exact coverage
and separation of the signed rows, including for the uniform distribution. -/
theorem saturated_perfect [Fintype J] [Nonempty J] (rows : J → I → Bool)
    {t : ℕ} {D : ℤ} (room : 2 * t + 1 ≤ Fintype.card I)
    (lo : (Fintype.card I : ℤ) - 2 * t - 2 ≤ D)
    (hi : D < (Fintype.card I : ℤ) - 2 * t)
    (p : (I → Bool) → ℝ) (pos : ∀ y, 0 < p y) (total : ∑ y, p y = 1)
    (cover : ∀ y, ∃ j, bad D (rows j) y)
    (cap : ∀ j, mass p (bad D (rows j)) ≤ 1 / Fintype.card J) :
    Covers (antipodes rows) t ∧ Separated (antipodes rows) t := by
  obtain ⟨_, unique⟩ := equal_caps p (fun y => (pos y).le) total
    (fun j => bad D (rows j)) cover cap
  exact partition_perfect rows room lo hi (fun y => unique y (pos y))

end Codes

assert_kernel_only TetraStereo.Combinatorics.ContactSaturation.saturation
assert_kernel_only TetraStereo.Combinatorics.ContactSaturation.equal_caps
assert_kernel_only TetraStereo.Combinatorics.ContactSaturation.centered_of_rows
assert_kernel_only TetraStereo.Combinatorics.ContactSaturation.row_saturation
assert_kernel_only TetraStereo.Combinatorics.ContactSaturation.classification_of_caps
assert_kernel_only TetraStereo.Combinatorics.ContactSaturation.opposite_score
assert_kernel_only TetraStereo.Combinatorics.ContactSaturation.bad_iff_balls
assert_kernel_only TetraStereo.Combinatorics.ContactSaturation.partition_perfect
assert_kernel_only TetraStereo.Combinatorics.ContactSaturation.saturated_perfect

end TetraStereo.Combinatorics.ContactSaturation

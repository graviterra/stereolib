import TetraStereo.Replication.PairPanel
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Necessary directions for every fixed panel

The rows with enough weight at coordinate i must, on their own,
distinguish every vector by linear measurements.
-/
noncomputable section
namespace Replication.PairPanel
open Finset

variable {I J : Type*} [Fintype I] [DecidableEq I]
variable {g B : ℝ} {P : J → I → ℝ}

def rest (p : I → ℝ) (i : I) : ℝ := ∑ j ∈ univ.erase i, p j

def Strong (g B : ℝ) (i : I) (p : I → ℝ) : Prop :=
  0 < p i ∧ B * rest p i ≤ g * p i

theorem rest_nonneg {p : I → ℝ} (hp : ∀ j, 0 ≤ p j) (i : I) : 0 ≤ rest p i :=
  sum_nonneg fun j _ => hp j

theorem rest_ge {p : I → ℝ} (hp : ∀ j, 0 ≤ p j) {i j : I} (hj : j ≠ i) :
    p j ≤ rest p i :=
  single_le_sum (f := p) (fun t _ => hp t) (mem_erase.mpr ⟨hj, mem_univ _⟩)

theorem Strong.unique {p : I → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hg : 0 < g) (hB : g < B) {i j : I} (hi : Strong g B i p) (hj : Strong g B j p) :
    i = j := by
  by_contra h
  have hpos := hg.trans hB
  have a := (mul_le_mul_of_nonneg_left (rest_ge hp (Ne.symm h)) hpos.le).trans hi.2
  have b := (mul_le_mul_of_nonneg_left (rest_ge hp h) hpos.le).trans hj.2
  linarith [mul_lt_mul_of_pos_right hB hi.1, mul_lt_mul_of_pos_right hB hj.1]

private theorem uniform_pos {A : Type*} [Fintype A] (f : A → ℝ) (h : ∀ a, 0 < f a) :
    ∃ t : ℝ, 0 < t ∧ ∀ a, t ≤ f a := by
  classical
  by_cases he : (univ : Finset A).Nonempty
  · obtain ⟨a, _, ha⟩ := exists_min_image _ f he
    exact ⟨f a, h a, fun b => ha b (mem_univ _)⟩
  · exact ⟨1, one_pos, fun a => (he ⟨a, mem_univ _⟩).elim⟩

variable [Fintype J]

/-- Outside this cone the second vector wins throughout a common box
of strictly positive width. -/
private theorem slack (hp : ∀ a j, 0 ≤ P a j) (hg : 0 < g) (hB : g < B) (i : I) :
    ∃ t : ℝ, 0 < t ∧ t ≤ B - g ∧ ∀ a, ¬ Strong g B i (P a) →
      (g+t) * P a i ≤ (B-t) * rest (P a) i := by
  let f := fun a => if g * P a i < B * rest (P a) i then
      (B * rest (P a) i - g * P a i) / (P a i + rest (P a) i + 1) else 1
  have pos (a : J) : 0 < f a := by
    unfold f
    split
    · exact div_pos (by linarith) (by linarith [hp a i, rest_nonneg (hp a) i])
    · exact one_pos
  obtain ⟨s, hs, bound⟩ := uniform_pos f pos
  let t := min s (B-g)
  have ht : 0 < t := lt_min hs (sub_pos.mpr hB)
  have le : t ≤ B-g := min_le_right _ _
  refine ⟨t, ht, le, fun a ha => ?_⟩
  rcases (hp a i).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact mul_nonneg (by linarith) (rest_nonneg (hp a) i)
  · have hh : g * P a i < B * rest (P a) i :=
      lt_of_not_ge fun hle => ha ⟨h, hle⟩
    have z : t ≤ f a := (min_le_left _ _).trans (bound a)
    simp only [f, if_pos hh] at z
    have z' := (le_div_iff₀ (by linarith [rest_nonneg (hp a) i] :
        0 < P a i + rest (P a) i + 1)).mp z
    linarith

private theorem box_score {i : I} {t : ℝ} {p x y : I → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hi : x i ≤ g + t) (hy : y i = 0)
    (ho : ∀ j, j ≠ i → x j ≤ t ∧ y j = B)
    (hle : (g+t) * p i ≤ (B-t) * rest p i) : observe p x y = score p y := by
  apply max_eq_right
  unfold score
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun j => p j * y j) (mem_univ i)]
  have z : (∑ j ∈ univ.erase i, p j * x j) ≤ t * rest p i := by
    rw [rest, mul_sum]
    exact sum_le_sum fun j hj => by
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left (ho j (mem_erase.mp hj).1).1 (hp j)
  have w : (∑ j ∈ univ.erase i, p j * y j) = B * rest p i := by
    rw [rest, mul_sum]
    exact sum_congr rfl fun j hj => by rw [(ho j (mem_erase.mp hj).1).2, mul_comm]
  rw [hy, mul_zero, zero_add, w]
  linarith [mul_le_mul_of_nonneg_left hi (hp i)]

/-- For each i the rows in its cone must have zero common kernel. -/
theorem necessary [Nontrivial I] (hg : 0 < g) (hB : g < B)
    (hp : ∀ a j, 0 ≤ P a j) (ok : Identifies g B P) (i : I)
    (w : I → ℝ) (hw : ∀ a, Strong g B i (P a) → score (P a) w = 0) : w = 0 := by
  obtain ⟨t, ht, tle, blind⟩ := slack hp hg hB i
  obtain ⟨s, hs, small⟩ := uniform_pos (fun j => t / 2 / (|w j| + 1))
    (fun j => div_pos (by linarith) (by linarith [abs_nonneg (w j)]))
  let x (j : I) := (if i = j then g else 0) + t / 2
  let u (j : I) := x j + s * w j
  let y (j : I) := if i = j then 0 else B
  have step (j : I) : |s * w j| ≤ t/2 := by
    have h := (le_div_iff₀ (by linarith [abs_nonneg (w j)] : 0 < |w j| + 1)).mp (small j)
    rw [abs_mul, abs_of_pos hs]
    linarith
  have hx : g ≤ x i ∧ x i ≤ g+t := by
    simp only [x, if_true]
    constructor <;> linarith
  have hu : g ≤ u i ∧ u i ≤ g+t := by
    have a := abs_le.mp (step i)
    simp only [u, x, if_true]
    constructor <;> linarith
  have ox (j : I) (h : j ≠ i) : 0 ≤ x j ∧ x j ≤ t := by
    simp only [x, if_neg h.symm, zero_add]
    constructor <;> linarith
  have ou (j : I) (h : j ≠ i) : 0 ≤ u j ∧ u j ≤ t := by
    have a := abs_le.mp (step j)
    simp only [u, x, if_neg h.symm, zero_add]
    constructor <;> linarith
  have yi : y i = 0 := if_pos rfl
  have yo (j : I) (h : j ≠ i) : y j = B := if_neg h.symm
  have good (z : I → ℝ) (zi : g ≤ z i ∧ z i ≤ g+t)
      (zo : ∀ j, j ≠ i → 0 ≤ z j ∧ z j ≤ t) : Separated g B z y := by
    obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨fun l => ?_, fun l => ?_, ⟨i, by rw [yi]; linarith⟩, ⟨j, ?_⟩⟩
    · by_cases hl : l = i
      · subst l; constructor <;> linarith
      · exact ⟨(zo l hl).1, by linarith [(zo l hl).2]⟩
    · unfold y
      split <;> constructor <;> linarith
    · rw [yo j hj]
      linarith [(zo j hj).2]
  have data (a : J) : observe (P a) x y = observe (P a) u y := by
    by_cases ha : Strong g B i (P a)
    · have e : score (P a) u = score (P a) x + s * score (P a) w := by
        simp only [score, u, mul_add, sum_add_distrib, mul_sum]
        congr 1
        exact sum_congr rfl fun j _ => by ring
      rw [observe, observe, e, hw a ha, mul_zero, add_zero]
    · rw [box_score (hp a) hx.2 yi (fun j hj => ⟨(ox j hj).2, yo j hj⟩) (blind a ha),
          box_score (hp a) hu.2 yi (fun j hj => ⟨(ou j hj).2, yo j hj⟩) (blind a ha)]
  have same : x = u := by
    rcases ok x y u y (good x hx ox) (good u hu ou) data with h | h
    · exact h.1
    · exact h.1.trans h.2
  funext j
  have h : x j = x j + s * w j := congrFun same j
  exact (mul_eq_zero.mp (show s * w j = 0 by linarith)).resolve_left hs.ne'

/-- Even real queries of unrestricted length need d² rows. -/
theorem count_lower [Nontrivial I] (hg : 0 < g) (hB : g < B)
    (hp : ∀ a j, 0 ≤ P a j) (ok : Identifies g B P) :
    Fintype.card I ^ 2 ≤ Fintype.card J := by
  classical
  let A (i : I) := {a : J // Strong g B i (P a)}
  have many (i : I) : Nonempty (I ↪ A i) := by
    let L : (I → ℝ) →ₗ[ℝ] (A i → ℝ) := {
      toFun := fun w a => score (P a.val) w
      map_add' := by
        intro x y
        funext a
        simp [score, mul_add, sum_add_distrib]
      map_smul' := by
        intro c x
        funext a
        simp only [score, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun j _ => by ring }
    have inj : Function.Injective L := by
      intro x y hxy
      apply sub_eq_zero.mp
      apply necessary hg hB hp ok i
      intro a ha
      change L (x-y) ⟨a, ha⟩ = 0
      rw [map_sub, hxy, sub_self]
      rfl
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj
  let e (i : I) : I ↪ A i := (many i).some
  let f := fun t : I × I => (e t.1 t.2).val
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    change (e i j).val = (e k l).val at eq
    have hk : Strong g B k (P (e i j).val) := by rw [eq]; exact (e k l).property
    have hi : i = k := Strong.unique (hp _) hg hB (e i j).property hk
    subst k
    have hj := (e i).injective (Subtype.ext eq)
    rw [hj]
  simpa only [Fintype.card_prod, sq] using Fintype.card_le_of_injective f hf

#print axioms Strong.unique
#print axioms necessary
#print axioms count_lower
end Replication.PairPanel

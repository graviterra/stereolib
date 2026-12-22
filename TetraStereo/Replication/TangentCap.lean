import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Graviterra. A single convex hull query with a moving target. Each query
uses only the origin and one fixed positive label on each ordinary axis.
A feasible auxiliary barycenter lies in a clipped halfspace.
-/

noncomputable section
namespace Replication.Tangent
open Finset

abbrev Pt (k : ℕ) := (Fin k → ℝ) × ℝ
abbrev Idx (k : ℕ) := Fin k → ℕ
variable {k : ℕ}

def height (u : Idx k) : ℝ := 1 + ∑ i, (u i : ℝ)

def axis (i : Fin k) (s : ℕ) : Pt k :=
  (fun j => if i = j then ((s : ℝ)^2)⁻¹ else 0, 0)

def basis (u : Idx k) : Set (Pt k) :=
  insert 0 (Set.range fun i => axis i (u i))

def target (u : Idx k) : Pt k := (0, (height u)⁻¹)

def hit (u : Idx k) (Q : Set (Pt k)) : Prop :=
  target u ∈ convexHull ℝ (basis u ∪ Q)

def score (u : Idx k) (p : Pt k) : ℝ :=
  height u * p.2 + ∑ i, (u i : ℝ)^2 * p.1 i

def clipped (y : Pt k) : Prop := ∀ i, y.1 i ≤ 0

theorem height_pos (u : Idx k) : 0 < height u := by
  unfold height
  positivity

theorem score_mix (u : Idx k) (p q : Pt k) (a b : ℝ) :
    score u (a • p + b • q) = a * score u p + b * score u q := by
  simp only [score, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  simp only [mul_left_comm (a := a), mul_left_comm (a := b)]
  ring

theorem score_target (u : Idx k) : score u (target u) = 1 := by
  simp [score, target, (height_pos u).ne']

private theorem basis_bounds (u : Idx k) {x : Pt k}
    (hx : x ∈ convexHull ℝ (basis u)) :
    x.2 = 0 ∧ (∀ i, 0 ≤ x.1 i) ∧ score u x ≤ 1 := by
  let A := {x : Pt k | x.2 = 0 ∧ (∀ i, 0 ≤ x.1 i) ∧ score u x ≤ 1}
  have sub : basis u ⊆ A := by
    rintro p (rfl | ⟨i, rfl⟩)
    · simp [A, score]
    refine ⟨rfl, ?_, ?_⟩
    · intro j
      simp only [axis]
      split <;> positivity
    · simp only [score, axis, mul_zero, zero_add, mul_ite, sum_ite_eq, mem_univ,
        if_true]
      by_cases hz : (u i : ℝ) = 0 <;> simp [hz]
  have cv : Convex ℝ A := by
    rintro p ⟨hp, hp', hp''⟩ q ⟨hq, hq', hq''⟩ a b ha hb hab
    refine ⟨by simp [hp, hq], ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg ha (hp' i)) (mul_nonneg hb (hq' i))
    · rw [score_mix]
      nlinarith [mul_le_mul_of_nonneg_left hp'' ha, mul_le_mul_of_nonneg_left hq'' hb]
  exact convexHull_min sub cv hx

theorem barycenter {u : Idx k} {Q : Set (Pt k)} (h : hit u Q) :
    ∃ y ∈ convexHull ℝ Q, clipped y ∧ 1 ≤ score u y := by
  have ne : Q.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, hit, Set.union_empty] at h
    have hz := (basis_bounds u h).1
    exact (inv_pos.mpr (height_pos u)).ne' hz
  have bn : (basis u).Nonempty := ⟨0, Or.inl rfl⟩
  rw [hit, convexHull_union bn ne, mem_convexJoin] at h
  obtain ⟨x, hx, y, hy, a, b, ha, hb, hab, eq⟩ := h
  obtain ⟨hx0, hx1, hx2⟩ := basis_bounds u hx
  have pos : 0 < b := by
    rcases hb.eq_or_lt with he | hp
    · have hz := congrArg Prod.snd eq
      simp [← he, hx0, target] at hz
      exact False.elim ((height_pos u).ne hz)
    · exact hp
  refine ⟨y, hy, ?_, ?_⟩
  · intro i
    have hz := congrFun (congrArg Prod.fst eq) i
    simp [target] at hz
    exact nonpos_of_mul_nonpos_right (by linarith [mul_nonneg ha (hx1 i)] :
      b * y.1 i ≤ 0) pos
  · have he : a * score u x + b * score u y = 1 := by
      rw [← score_mix, eq, score_target]
    exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_left hx2 ha] :
      b * 1 ≤ b * score u y) pos

/-- An auxiliary barycenter in the clipped cap gives a positive query. -/
theorem hit_of_cap {u : Idx k} (hu : ∀ i, 0 < u i) {Q : Set (Pt k)} {y : Pt k}
    (hy : y ∈ convexHull ℝ Q) (cl : clipped y) (sc : 1 ≤ score u y) : hit u Q := by
  let w : Option (Option (Fin k)) → ℝ
    | none => 1
    | some none => score u y - 1
    | some (some j) => -((u j : ℝ)^2 * y.1 j)
  let z : Option (Option (Fin k)) → Pt k
    | none => y
    | some none => 0
    | some (some j) => axis j (u j)
  let F := insertNone (insertNone (univ : Finset (Fin k)))
  have hw : ∀ i ∈ F, 0 ≤ w i := by
    rintro (_ | _ | j) _
    · exact zero_le_one
    · exact sub_nonneg.mpr sc
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (cl j))
  have hw' : 0 < ∑ i ∈ F, w i := by
    unfold F
    rw [sum_insertNone]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (sum_nonneg fun i hi => hw (some i) (some_mem_insertNone.mpr hi))
  have hz : ∀ i ∈ F, z i ∈ basis u ∪ convexHull ℝ Q := by
    rintro (_ | _ | j) _
    · exact Or.inr hy
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
  have weights : ∑ i ∈ F, w i = height u * y.2 := by
    dsimp [F]
    rw [sum_insertNone, sum_insertNone]
    simp only [w, score, sum_neg_distrib]
    ring
  have cert : ∑ i ∈ F, w i • z i = ((0, y.2) : Pt k) := by
    dsimp [F]
    rw [sum_insertNone, sum_insertNone]
    apply Prod.ext
    · funext i
      have hp : (u i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hu i)).ne'
      simp [w, z, axis, Prod.fst_sum, Finset.sum_apply, mul_ite]
      field_simp
      ring
    · simp [w, z, axis, Prod.snd_sum]
  have cm := F.centerMass_mem_convexHull hw hw' hz
  have ce : F.centerMass w z = target u := by
    have yp : y.2 ≠ 0 := by intro he; rw [weights, he, mul_zero] at hw'; exact lt_irrefl _ hw'
    rw [centerMass, weights, cert]
    apply Prod.ext
    · simp [target]
    · simp [target, mul_comm, yp]
  rwa [ce, convexHull_convexHull_union_right] at cm

theorem cap_iff {u : Idx k} (hu : ∀ i, 0 < u i) (Q : Set (Pt k)) :
    hit u Q ↔ ∃ y ∈ convexHull ℝ Q, clipped y ∧ 1 ≤ score u y :=
  ⟨barycenter, fun ⟨_, hy, cl, sc⟩ => hit_of_cap hu hy cl sc⟩

#print axioms barycenter
#print axioms hit_of_cap
#print axioms cap_iff

end Replication.Tangent

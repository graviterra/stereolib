import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A family of tests for a fixed placement in a generalized convex shelling.
A positive answer is membership of the origin in a genuine convex hull.
Each test uses one point of each signed pair, never both.
-/
noncomputable section
namespace Replication.Auxiliary
open Finset

abbrev Point (J : Type) := (J → ℝ) × ℝ

variable {J : Type} [Fintype J]

def value (r : J → ℝ) (q : Point J) : ℝ :=
  q.2 + ∑ j, r j * q.1 j

def tip (J : Type) : Point J := (0, 1)

def sign (b : Bool) : ℝ := if b then 1 else -1

variable [DecidableEq J]

def leaf (j : J) (t : ℝ) (b : Bool) : Point J :=
  (fun i => if j = i then sign b else 0, -(t * sign b))

def panel (r : J → ℝ) (s : J → Bool) : Set (Point J) :=
  insert (tip J) (Set.range fun j => leaf j (r j) (s j))

def detected (r : J → ℝ) (Q : Set (Point J)) : Prop :=
  ∃ s, (0 : Point J) ∈ convexHull ℝ (panel r s ∪ Q)

private def secondary (s : J → Bool) (p : Point J) : ℝ :=
  ∑ i, sign (s i) * p.1 i

private def side (r : J → ℝ) (s : J → Bool) : Set (Point J) :=
  {p | 0 ≤ value r p ∧ (value r p = 0 → 0 < secondary s p)}

omit [DecidableEq J] in
private theorem side_convex (r : J → ℝ) (s : J → Bool) : Convex ℝ (side r s) := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ value r x ∧ (value r x = 0 → 0 < secondary s x) at hx
  change 0 ≤ value r y ∧ (value r y = 0 → 0 < secondary s y) at hy
  have hv : value r (a • x + b • y) = a * value r x + b * value r y := by
    simp only [value, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, sum_add_distrib]
    simp only [mul_left_comm (a := a), mul_left_comm (a := b)]
    ring
  have hs : secondary s (a • x + b • y) = a * secondary s x + b * secondary s y := by
    simp only [secondary, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, Finset.mul_sum, sum_add_distrib]
    simp only [mul_left_comm (a := a), mul_left_comm (a := b)]
  change 0 ≤ value r _ ∧ (value r _ = 0 → 0 < secondary s _)
  rw [hv, hs]
  have na := mul_nonneg ha hx.1
  have nb := mul_nonneg hb hy.1
  refine ⟨add_nonneg na nb, fun he => ?_⟩
  rcases ha.eq_or_lt with hz | hap
  · subst a
    have by1 : b = 1 := by linarith
    subst b
    simpa using hy.2 (by simpa using he)
  rcases hb.eq_or_lt with hz | hbp
  · subst b
    have ax1 : a = 1 := by linarith
    subst a
    simpa using hx.2 (by simpa using he)
  have hax := (mul_eq_zero.mp (show a * value r x = 0 by linarith)).resolve_left hap.ne'
  have hby := (mul_eq_zero.mp (show b * value r y = 0 by linarith)).resolve_left hbp.ne'
  exact add_pos (mul_pos hap (hx.2 hax)) (mul_pos hbp (hy.2 hby))

private theorem necessary {r : J → ℝ} {Q : Set (Point J)} (h : detected r Q) :
    ∃ q ∈ Q, value r q ≤ 0 := by
  by_contra! hn
  obtain ⟨s, h0⟩ := h
  have sub : panel r s ∪ Q ⊆ side r s := by
    rintro p (hp | hq)
    · rcases hp with rfl | ⟨j, rfl⟩
      · simp [side, tip, value]
      · have hv : value r (leaf j (r j) (s j)) = 0 := by
          simp [value, leaf, mul_ite]
        have hs : secondary s (leaf j (r j) (s j)) = 1 := by
          simp [secondary, leaf, mul_ite]
          cases s j <;> norm_num [sign]
        simp [side, hv, hs]
    · exact ⟨(hn p hq).le, fun he => False.elim ((hn p hq).ne' he)⟩
  have bad := convexHull_min sub (side_convex r s) h0
  simp [side, value, secondary] at bad

private theorem sufficient {r : J → ℝ} {Q : Set (Point J)} {q : Point J}
    (hq : q ∈ Q) (h : value r q ≤ 0) : detected r Q := by
  let s : J → Bool := fun j => decide (q.1 j ≤ 0)
  have sg (j : J) : |q.1 j| * sign (s j) = -q.1 j := by
    by_cases hj : q.1 j ≤ 0
    · simp [sign, s, hj, abs_of_nonpos hj]
    · simp [sign, s, hj, abs_of_pos (lt_of_not_ge hj)]
  refine ⟨s, ?_⟩
  let w : Option (Option J) → ℝ
    | none => 1
    | some none => -value r q
    | some (some j) => |q.1 j|
  let z : Option (Option J) → Point J
    | none => q
    | some none => tip J
    | some (some j) => leaf j (r j) (s j)
  let F := insertNone (insertNone (univ : Finset J))
  have hw : ∀ i ∈ F, 0 ≤ w i := by
    rintro (_ | _ | j) _
    · exact zero_le_one
    · exact neg_nonneg.mpr h
    · exact abs_nonneg _
  have hw' : 0 < ∑ i ∈ F, w i := by
    dsimp [F]
    rw [sum_insertNone, sum_insertNone]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (add_nonneg (neg_nonneg.mpr h) (sum_nonneg fun _ _ => abs_nonneg _))
  have hz : ∀ i ∈ F, z i ∈ panel r s ∪ Q := by
    rintro (_ | _ | j) _
    · exact Or.inr hq
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
  have cert : ∑ i ∈ F, w i • z i = 0 := by
    dsimp [F]
    rw [sum_insertNone, sum_insertNone]
    apply Prod.ext
    · funext i
      simp [w, z, tip, leaf, Prod.fst_sum, Finset.sum_apply, mul_ite, sg]
    · have term (j : J) : |q.1 j| * -(r j * sign (s j)) = r j * q.1 j := by
        rw [mul_neg, mul_left_comm, sg]
        ring
      simp [w, z, tip, leaf, Prod.snd_sum, term, value]
  have cm := F.centerMass_mem_convexHull hw hw' hz
  simpa [centerMass, cert] using cm

/-- The disjunction over signed panels tests a single halfspace on the auxiliaries. -/
theorem detected_iff (r : J → ℝ) (Q : Set (Point J)) :
    detected r Q ↔ ∃ q ∈ Q, value r q ≤ 0 :=
  ⟨necessary, fun ⟨_, hq, h⟩ => sufficient hq h⟩

#print axioms detected_iff

end Replication.Auxiliary

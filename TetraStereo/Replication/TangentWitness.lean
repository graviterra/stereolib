import TetraStereo.Replication.TangentCap

/-!
Graviterra. When a query succeeds with all neighboring queries false,
it is witnessed by an actual auxiliary point. This does not assume
where rival sets of auxiliary points are placed.
-/
noncomputable section
namespace Replication.Tangent
open Finset

variable {k : ℕ} {u v : Idx k} {Q : Set (Pt k)}

def up (u : Idx k) (i : Fin k) := Function.update u i (u i + 1)
def dn (u : Idx k) (i : Fin k) := Function.update u i (u i - 1)

theorem score_change (q : Pt k) (u : Idx k) (i : Fin k) (j : ℕ) :
    score (Function.update u i j) q - score u q =
    ((j : ℝ) - u i) * (q.2 + ((j : ℝ) + u i) * q.1 i) := by
  have diff (f : Fin k → ℕ → ℝ) :
      (∑ t, f t (Function.update u i j t)) - (∑ t, f t (u t)) = f i j - f i (u i) := by
    rw [← sum_sub_distrib, sum_eq_single i]
    · rw [Function.update_self]
    · intro t _ h
      simp [Function.update_of_ne h]
    · simp
  have h1 := diff (fun _ n => (n : ℝ))
  have h2 := diff (fun t n => (n : ℝ)^2 * q.1 t)
  unfold score height
  rw [sub_eq_iff_eq_add.mp h1, sub_eq_iff_eq_add.mp h2]
  ring

/-- The halfspace test is necessary even without clipping. -/
theorem raw_witness (h : hit u Q) : ∃ q ∈ Q, 1 ≤ score u q := by
  obtain ⟨y, hy, _, hs⟩ := barycenter h
  by_contra! hn
  have cv : Convex ℝ {p : Pt k | score u p < 1} := by
    intro p hp q hq a b ha hb hab
    change score u p < 1 at hp
    change score u q < 1 at hq
    change score u _ < _
    rw [score_mix]
    rcases ha.eq_or_lt with hz | hpos
    · have he : b = 1 := by linarith
      simpa [← hz, he] using hq
    · nlinarith [mul_lt_mul_of_pos_left hp hpos, mul_le_mul_of_nonneg_left hq.le hb]
  exact hs.not_gt (convexHull_min (fun p hp => hn p hp) cv hy)

private theorem interior (hu : ∀ i, 0 < u i) (ng : ∀ i, ¬ hit (up u i) Q)
    {y : Pt k} (hy : y ∈ convexHull ℝ Q) (cl : clipped y) (hs : 1 ≤ score u y) :
    ∀ i, y.1 i < 0 := by
  have yp : 0 < y.2 := by
    by_contra! hn
    have ne : score u y ≤ 0 := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (height_pos u).le hn)
      (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (cl i))
    linarith
  intro i
  rcases (cl i).lt_or_eq with h | h
  · exact h
  have hp : ∀ j, 0 < up u i j := by
    intro j
    by_cases e : j = i
    · subst j
      simp [up]
    · simpa [up, e] using hu j
  exfalso
  apply ng i
  apply hit_of_cap hp hy cl
  have ha := score_change y u i (u i + 1)
  simp [h] at ha
  unfold up
  linarith

theorem private_witness (hu : ∀ i, 0 < u i) (h : hit u Q) (ng : ∀ i, ¬ hit (up u i) Q) :
    ∃ q ∈ Q, clipped q ∧ 1 ≤ score u q := by
  obtain ⟨y, hy, cl, hs⟩ := barycenter h
  obtain ⟨q, hq, hsq⟩ := raw_witness h
  refine ⟨q, hq, ?_, hsq⟩
  have strict := interior hu ng hy cl hs
  intro i
  by_contra! hi
  let f (j : Fin k) := q.1 j / -y.1 j
  obtain ⟨j, _, hmax⟩ := exists_max_image univ f ⟨i, mem_univ i⟩
  let r := f j
  have hr : 0 ≤ r := (div_nonneg hi.le (neg_nonneg.mpr (strict i).le)).trans (hmax i (mem_univ i))
  have den : 0 < r + 1 := by linarith
  let a := r / (r + 1)
  let b := 1 / (r + 1)
  have ha : 0 ≤ a := div_nonneg hr den.le
  have hb : 0 ≤ b := div_nonneg zero_le_one den.le
  have ab : a + b = 1 := by unfold a b; rw [← add_div, div_self den.ne']
  let p := a • y + b • q
  have hp : p ∈ convexHull ℝ Q :=
    convex_convexHull ℝ Q hy (subset_convexHull ℝ Q hq) ha hb ab
  have sp : 1 ≤ score u p := by
    rw [show p = a • y + b • q from rfl, score_mix]
    nlinarith [mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_left hsq hb]
  have coord (l : Fin k) : p.1 l = (r * y.1 l + q.1 l) / (r + 1) := by
    change a * y.1 l + b * q.1 l = _
    unfold a b
    ring
  have cp : clipped p := by
    intro l
    rw [coord]
    apply div_nonpos_of_nonpos_of_nonneg _ den.le
    have ml : q.1 l ≤ r * -y.1 l :=
      (div_le_iff₀ (neg_pos.mpr (strict l))).mp (hmax l (mem_univ l))
    linarith
  have zj : p.1 j = 0 := by
    rw [coord]
    have ej : q.1 j = r * -y.1 j := (div_eq_iff (neg_ne_zero.mpr (strict j).ne)).mp rfl
    rw [show r * y.1 j + q.1 j = 0 by linarith, zero_div]
  exact (interior hu ng hp cp sp j).ne zj

def peak (u : Idx k) (q : Pt k) : Prop :=
  clipped q ∧ ∀ i, q.2 + (2 * (u i : ℝ) + 1) * q.1 i < 0 ∧
    0 < q.2 + (2 * (u i : ℝ) - 1) * q.1 i

theorem isolated (hu : ∀ i, 2 ≤ u i) (h : hit u Q)
    (ng : ∀ i, ¬ hit (up u i) Q) (ng' : ∀ i, ¬ hit (dn u i) Q) :
    ∃ q ∈ Q, peak u q := by
  obtain ⟨q, hq, cq, sq⟩ := private_witness (fun i => by have := hu i; omega) h ng
  refine ⟨q, hq, cq, ?_⟩
  intro i
  have pos (j : Fin k) : 0 < up u i j ∧ 0 < dn u i j := by
    by_cases e : j = i
    · subst j
      simp only [up, dn, Function.update_self]
      have := hu i
      omega
    · simp only [up, dn, Function.update_of_ne e]
      have := hu j
      omega
  have hp := subset_convexHull ℝ Q hq
  have less : score (up u i) q < 1 := lt_of_not_ge fun he =>
    ng i (hit_of_cap (fun j => (pos j).1) hp cq he)
  have less' : score (dn u i) q < 1 := lt_of_not_ge fun he =>
    ng' i (hit_of_cap (fun j => (pos j).2) hp cq he)
  have upc := score_change q u i (u i + 1)
  have dnc := score_change q u i (u i - 1)
  rw [Nat.cast_add, Nat.cast_one] at upc
  rw [Nat.cast_sub (by have := hu i; omega), Nat.cast_one] at dnc
  unfold up at less
  unfold dn at less'
  constructor <;> linarith

theorem peak_unique {q : Pt k} (hu : peak u q) (hv : peak v q) : u = v := by
  have le {r s : Idx k} (hr : peak r q) (hs : peak s q) (i : Fin k) : s i ≤ r i := by
    by_contra! hn
    have hc : (r i : ℝ) + 1 ≤ s i := by exact_mod_cast (show r i + 1 ≤ s i by omega)
    have hp := mul_le_mul_of_nonpos_right (show 2*(r i : ℝ)+1 ≤ 2*(s i : ℝ)-1 by
      linarith) (hr.1 i)
    linarith [(hr.2 i).1, (hs.2 i).2]
  exact funext fun i => le_antisymm (le hv hu i) (le hu hv i)

#print axioms score_change
#print axioms raw_witness
#print axioms private_witness
#print axioms isolated
#print axioms peak_unique

end Replication.Tangent

import TetraStereo.Replication.Fiber
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Support tests for robust hiding

Nonnegative observations suffice to test for one common protected
mixture. Their dependence on the required radius is affine.
-/

noncomputable section
namespace Replication.Fiber
open Finset

variable {I J E : Type*} [Fintype I] [Nonempty I] [Fintype J]
  [Fintype E] [Nonempty E]

def value (w z : J → ℝ) : ℝ := ∑ j, w j * z j

def height (f : I → J → ℝ) (w : J → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => value w (f i))

lemma value_le (f : I → J → ℝ) (w : J → ℝ) (i : I) :
    value w (f i) ≤ height f w :=
  le_sup' (fun a => value w (f a)) (mem_univ i)

lemma witness (f : I → J → ℝ) (w : J → ℝ) : ∃ i, height f w = value w (f i) := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' univ_nonempty (fun i => value w (f i))
  exact ⟨i, h⟩

omit [Nonempty I] in
lemma value_mean (f : I → J → ℝ) (p : I → ℝ) (w : J → ℝ) :
    value w (mean f p) = ∑ i, p i * value w (f i) := by
  simp only [value, mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma upper (f : I → J → ℝ) {p : I → ℝ} (hp : p ∈ stdSimplex ℝ I)
    (w : J → ℝ) : value w (mean f p) ≤ height f w := by
  rw [value_mean]
  calc
    _ ≤ ∑ i, p i * height f w := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (value_le f w i) (hp.1 i)
    _ = _ := by rw [← sum_mul, hp.2, one_mul]

omit [Nonempty I] [Fintype J] in
lemma convex_means (f : I → J → ℝ) : Convex ℝ (mean f '' stdSimplex ℝ I) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  refine ⟨_, convex_stdSimplex ℝ I hp hq ha hb hab, ?_⟩
  funext j
  simp only [mean, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, sum_add_distrib, mul_sum]

omit [Nonempty I] [Fintype J] in
lemma compact_means (f : I → J → ℝ) : IsCompact (mean f '' stdSimplex ℝ I) := by
  refine (isCompact_stdSimplex I).image ?_
  unfold mean
  fun_prop

/-- Separation with no sign restrictions on the scores. -/
theorem support_iff (f : I → J → ℝ) (y : J → ℝ) :
    (∃ w ∈ stdSimplex ℝ I, y ≤ mean f w) ↔
      ∀ c : J → ℝ, 0 ≤ c → value c y ≤ height f c := by
  classical
  constructor
  · rintro ⟨p, hp, h⟩ c hc
    exact le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hc j))
      (upper f hp c)
  · intro h
    by_contra hn
    have sep : Disjoint (mean f '' stdSimplex ℝ I) (Set.Ici y) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hle
      exact hn ⟨p, hp, hle⟩
    obtain ⟨L, u, v, hL, huv, hV⟩ := geometric_hahn_banach_compact_closed
      (convex_means f) (compact_means f) (convex_Ici y) isClosed_Ici sep
    have hy : v < L y := hV y Set.self_mem_Ici
    let c : J → ℝ := fun j => L (Pi.single j 1)
    have pos : 0 ≤ c := by
      intro j
      by_contra! bad
      change c j < 0 at bad
      let t := (L y - v) / (-c j)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.le) (neg_nonneg.mpr bad.le)
      have hstep : 0 ≤ (Pi.single j (1 : ℝ) : J → ℝ) :=
        fun i => (single_mem_stdSimplex ℝ j).1 i
      have htV := hV (y + t • (Pi.single j 1 : J → ℝ))
        (le_add_of_nonneg_right (smul_nonneg ht hstep))
      rw [map_add, map_smul, smul_eq_mul] at htV
      change v < L y + t * c j at htV
      have hmul : t * (-c j) = L y - v := div_mul_cancel₀ _ (neg_ne_zero.mpr bad.ne)
      linarith
    have repr (z : J → ℝ) : L z = value c z := by
      conv_lhs => rw [pi_eq_sum_univ' z]
      rw [map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    obtain ⟨i, hi⟩ := witness f c
    have hi' : f i ∈ mean f '' stdSimplex ℝ I := by
      refine ⟨_, single_mem_stdSimplex ℝ i, ?_⟩
      funext j
      simp [mean, Pi.single_apply]
    have hiL := hL (f i) hi'
    rw [repr] at hy hiL
    linarith [h c pos]

namespace Moves
variable (d : Moves I E) (f : I → J → ℝ)

/-- Lost supporting value per unit increase of the radius. -/
def cost (c : J → ℝ) : ℝ := d.mass * height f c - value c (d.offset f)

omit [Nonempty I] in
lemma value_table (r : ℝ) (i : I) (c : J → ℝ) :
    value c (d.table f r i) =
      (1 - r * d.mass) * value c (f i) + r * value c (d.offset f) := by
  simp only [value, table, mul_add, mul_sum, sum_add_distrib]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem height_table {r : ℝ} (cap : r * d.mass ≤ 1) (c : J → ℝ) :
    height (d.table f r) c = height f c - r * d.cost f c := by
  apply le_antisymm
  · apply sup'_le
    intro i _
    rw [d.value_table]
    unfold cost
    linarith [mul_le_mul_of_nonneg_left (value_le f c i) (sub_nonneg.mpr cap)]
  · obtain ⟨i, hi⟩ := witness f c
    apply le_trans _ (value_le (d.table f r) c i)
    rw [d.value_table]
    unfold cost
    rw [hi]
    exact le_of_eq (by ring)

theorem cost_eq (c : J → ℝ) :
    d.cost f c =
      (∑ i, d.reserve i * (height f c - value c (f i))) + value c (d.damage f) := by
  have hd : value c (d.offset f) =
      value c (mean f d.reserve) - value c (d.damage f) := by
    simp only [value, offset, mul_sub, sum_sub_distrib]
  rw [cost, hd, value_mean, mass, sum_mul]
  simp only [mul_sub, sum_sub_distrib]
  ring

theorem cost_nonneg {c : J → ℝ} (hc : 0 ≤ c) : 0 ≤ d.cost f c := by
  rw [d.cost_eq]
  exact add_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (d.reserve_nonneg i) (sub_nonneg.mpr (value_le f c i)))
    (sum_nonneg fun j _ => mul_nonneg (hc j) (d.damage_nonneg f j))

theorem support_robust {y : J → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    (∃ p, d.Safe f y r p) ↔
      r * d.mass ≤ 1 ∧ ∀ c : J → ℝ, 0 ≤ c → value c y + r * d.cost f c ≤ height f c := by
  rw [d.robust_iff f hr, support_iff]
  exact and_congr_right fun cap => by simp_rw [d.height_table f cap, le_sub_iff_add_le]

end Moves
#print axioms support_iff
#print axioms Moves.height_table
#print axioms Moves.cost_eq
#print axioms Moves.cost_nonneg
#print axioms Moves.support_robust
end Replication.Fiber

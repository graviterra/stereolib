import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Robust mixtures for a score catalogue

A witness must remain a probability and dominate the target after every
allowed displacement of its weights. Displacements range over the convex hull
of a finite balanced list containing zero. The protected targets form the
ordinary downward hull of an explicit new catalogue up to a sharp mass cap.
-/

noncomputable section
namespace Replication.Fiber
open Finset

variable {I J E : Type*} [Fintype I] [Fintype E] [Nonempty E]

/-- Expected scores. The same linear map acts on signed perturbations. -/
def mean (f : I → J → ℝ) (p : I → ℝ) (j : J) : ℝ := ∑ i, p i * f i j

/-- A finite family of changes to the weights, preserving total mass. -/
structure Moves (I E : Type*) [Fintype I] where
  step : E → I → ℝ
  balance : ∀ e, ∑ i, step e i = 0
  idle : ∃ e, ∀ i, step e i = 0

def loss (g : E → ℝ) : ℝ := univ.sup' univ_nonempty (fun e => -g e)

lemma loss_le {g : E → ℝ} {a : ℝ} (h : ∀ e, -g e ≤ a) : loss g ≤ a :=
  sup'_le _ _ fun e _ => h e

lemma le_loss (g : E → ℝ) (e : E) : -g e ≤ loss g :=
  le_sup' (fun a => -g a) (mem_univ e)

lemma attain (g : E → ℝ) : ∃ e, loss g = -g e := by
  obtain ⟨e, _, he⟩ := exists_mem_eq_sup' univ_nonempty (fun e => -g e)
  exact ⟨e, he⟩

/-- The loss bound holds over the entire convex hull, with an attaining vertex. -/
lemma test_loss (g : E → ℝ) {x y r : ℝ} (hr : 0 ≤ r) :
    (∀ q ∈ stdSimplex ℝ E, y ≤ x + r * ∑ e, q e * g e) ↔ y + r * loss g ≤ x := by
  classical
  constructor
  · intro h
    obtain ⟨e, he⟩ := attain g
    have hw := h _ (single_mem_stdSimplex ℝ e)
    simp [Pi.single_apply] at hw
    rw [he]
    linarith
  · intro h q hq
    have hw : -loss g ≤ ∑ e, q e * g e := by
      calc
        -loss g = ∑ e, q e * -loss g := by rw [← sum_mul, hq.2, one_mul]
        _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
          (by linarith [le_loss g e]) (hq.1 e)
    linarith [mul_le_mul_of_nonneg_left hw hr]

namespace Moves
variable (d : Moves I E) (f : I → J → ℝ)

def reserve (i : I) : ℝ := loss (fun e => d.step e i)
def mass : ℝ := ∑ i, d.reserve i
def damage (j : J) : ℝ := loss (fun e => mean f (d.step e) j)

lemma reserve_nonneg (i : I) : 0 ≤ d.reserve i := by
  obtain ⟨e, he⟩ := d.idle
  simpa [reserve, he] using le_loss (fun a => d.step a i) e

lemma damage_nonneg (j : J) : 0 ≤ d.damage f j := by
  obtain ⟨e, he⟩ := d.idle
  simpa [damage, mean, he] using le_loss (fun a => mean f (d.step a) j) e

def displace (p : I → ℝ) (r : ℝ) (q : E → ℝ) (i : I) : ℝ :=
  p i + r * mean d.step q i

omit [Nonempty E] in
lemma total {p : I → ℝ} (hp : p ∈ stdSimplex ℝ I) (r : ℝ) (q : E → ℝ) :
    ∑ i, d.displace p r q i = 1 := by
  simp only [displace, mean, sum_add_distrib, hp.2, ← mul_sum]
  rw [sum_comm]
  simp [← mul_sum, d.balance]

omit [Nonempty E] in
lemma displace_mean (p : I → ℝ) (r : ℝ) (q : E → ℝ) (j : J) :
    mean f (d.displace p r q) j =
      mean f p j + r * ∑ e, q e * mean f (d.step e) j := by
  simp only [mean, displace, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  congr 1
  rw [sum_comm]

/-- Every allowed error must leave a feasible witness. -/
def Safe (y : J → ℝ) (r : ℝ) (p : I → ℝ) : Prop :=
  p ∈ stdSimplex ℝ I ∧ ∀ q ∈ stdSimplex ℝ E,
    d.displace p r q ∈ stdSimplex ℝ I ∧ y ≤ mean f (d.displace p r q)

/-- Exact constraints on one center. Different active errors can control
different probabilities and different scores. -/
theorem safe_iff {y : J → ℝ} {r : ℝ} {p : I → ℝ} (hr : 0 ≤ r) :
    d.Safe f y r p ↔ p ∈ stdSimplex ℝ I ∧ (∀ i, r * d.reserve i ≤ p i) ∧
      ∀ j, y j + r * d.damage f j ≤ mean f p j := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i => ?_, fun j => ?_⟩
    · rw [← zero_add (r * d.reserve i)]
      exact (test_loss _ hr).mp fun q hq => (h q hq).1.1 i
    · apply (test_loss _ hr).mp
      intro q hq
      rw [← d.displace_mean]
      exact (h q hq).2 j
  · rintro ⟨hp, hi, hj⟩
    refine ⟨hp, fun q hq => ⟨⟨fun i => ?_, d.total hp r q⟩, fun j => ?_⟩⟩
    · exact (test_loss (fun e => d.step e i) hr).mpr
        ((zero_add _).trans_le (hi i)) q hq
    · rw [d.displace_mean]
      exact (test_loss _ hr).mpr (hj j) q hq

/-- The fixed part of a protected score, per unit of radius. -/
def offset (j : J) : ℝ := mean f d.reserve j - d.damage f j

def table (r : ℝ) (i : I) (j : J) : ℝ :=
  (1 - r * d.mass) * f i j + r * d.offset f j

def center (r : ℝ) (w : I → ℝ) (i : I) : ℝ :=
  r * d.reserve i + (1 - r * d.mass) * w i

lemma center_ok {r : ℝ} {w : I → ℝ} (hr : 0 ≤ r) (cap : r * d.mass ≤ 1)
    (hw : w ∈ stdSimplex ℝ I) :
    d.center r w ∈ stdSimplex ℝ I ∧ ∀ i, r * d.reserve i ≤ d.center r w i := by
  have lower (i : I) : r * d.reserve i ≤ d.center r w i :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr cap) (hw.1 i))
  refine ⟨⟨fun i => (mul_nonneg hr (d.reserve_nonneg i)).trans (lower i), ?_⟩, lower⟩
  unfold center mass
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw.2]
  ring

lemma mean_table {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) (r : ℝ) (j : J) :
    mean (d.table f r) w j =
      mean f (d.center r w) j - r * d.damage f j := by
  simp only [mean, table, center, mul_add, add_mul, sum_add_distrib, mul_assoc]
  simp_rw [mul_left_comm (w _) (1 - r * d.mass) _, ← mul_sum, ← sum_mul, hw.2]
  unfold offset mean
  ring

lemma center_of_lower [Nonempty I] {p : I → ℝ} {r : ℝ}
    (hp : p ∈ stdSimplex ℝ I) (low : ∀ i, r * d.reserve i ≤ p i) :
    r * d.mass ≤ 1 ∧ ∃ w ∈ stdSimplex ℝ I, p = d.center r w := by
  have cap : r * d.mass ≤ 1 := by
    rw [mass, mul_sum, ← hp.2]
    exact sum_le_sum fun i _ => low i
  refine ⟨cap, ?_⟩
  rcases cap.eq_or_lt with he|hl
  · classical
    obtain ⟨a⟩ := ‹Nonempty I›
    refine ⟨_, single_mem_stdSimplex ℝ a, ?_⟩
    funext i
    have heq := (sum_eq_sum_iff_of_le (s := univ) (f := fun i => r * d.reserve i)
      (g := p) (fun k _ => low k)).mp (by rw [← mul_sum, hp.2]; exact he)
    simp [center, he, heq i (mem_univ i)]
  · have hpos : 0 < 1 - r * d.mass := sub_pos.mpr hl
    refine ⟨fun i => (p i - r * d.reserve i) / (1 - r * d.mass),
      ⟨fun i => div_nonneg (sub_nonneg.mpr (low i)) hpos.le, ?_⟩, ?_⟩
    · simp_rw [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, hp.2, ← mul_sum, ← div_eq_mul_inv]
      exact div_self hpos.ne'
    · funext i
      unfold center
      rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel]

/-- A protected center exists exactly when the cap and a single ordinary
mixture test hold, including at the cap itself. -/
theorem robust_iff [Nonempty I] {y : J → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    (∃ p, d.Safe f y r p) ↔
      r * d.mass ≤ 1 ∧ ∃ w ∈ stdSimplex ℝ I, y ≤ mean (d.table f r) w := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨h, low, bound⟩ := (d.safe_iff f hr).mp hp
    obtain ⟨cap, w, hw, rfl⟩ := d.center_of_lower h low
    refine ⟨cap, w, hw, fun j => ?_⟩
    rw [d.mean_table f hw]
    exact le_sub_iff_add_le.mpr (bound j)
  · rintro ⟨cap, w, hw, h⟩
    obtain ⟨hp, low⟩ := d.center_ok hr cap hw
    refine ⟨_, (d.safe_iff f hr).mpr ⟨hp, low, fun j => ?_⟩⟩
    apply le_sub_iff_add_le.mp
    rw [← d.mean_table f hw]
    exact h j

/-- At the mass cap every admissible center is forced. -/
theorem at_cap [Nonempty I] {y : J → ℝ} {r : ℝ} {p : I → ℝ}
    (hr : 0 ≤ r) (cap : r * d.mass = 1) :
    d.Safe f y r p ↔ p = (fun i => r * d.reserve i) ∧ ∀ j, y j ≤ r * d.offset f j := by
  constructor
  · intro h
    obtain ⟨hp, low, hs⟩ := (d.safe_iff f hr).mp h
    obtain ⟨_, w, hw, rfl⟩ := d.center_of_lower hp low
    refine ⟨by funext i; simp [center, cap], fun j => ?_⟩
    have hh := le_sub_iff_add_le.mpr (hs j)
    rw [← d.mean_table f hw] at hh
    simpa [table, cap, mean, ← sum_mul, hw.2] using hh
  · rintro ⟨rfl, h⟩
    apply (d.safe_iff f hr).mpr
    refine ⟨⟨fun i => mul_nonneg hr (d.reserve_nonneg i), by rw [← mul_sum]; exact cap⟩,
      fun _ => le_rfl, fun j => ?_⟩
    have hh := h j
    unfold offset at hh
    unfold mean at *
    simp only [mul_assoc, ← mul_sum]
    linarith

variable {A : Type*} [Fintype A] [Nonempty A] (a : Moves I A)

lemma mean_table_signed (p : I → ℝ) (r : ℝ) (j : J) :
    mean (d.table f r) p j =
      (1 - r * d.mass) * mean f p j + (∑ i, p i) * (r * d.offset f j) := by
  simp only [mean, table, mul_add, sum_add_distrib]
  simp_rw [mul_left_comm (p _) (1 - r * d.mass) _, ← mul_sum, ← sum_mul]

lemma damage_table {r : ℝ} (cap : r * d.mass ≤ 1) (j : J) :
    a.damage (d.table f r) j = (1 - r * d.mass) * a.damage f j := by
  have eval (e : A) : mean (d.table f r) (a.step e) j =
      (1 - r * d.mass) * mean f (a.step e) j := by
    rw [d.mean_table_signed, a.balance, zero_mul, add_zero]
  apply le_antisymm
  · apply loss_le
    intro e
    rw [eval, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (le_loss (fun b => mean f (a.step b) j) e)
      (sub_nonneg.mpr cap)
  · obtain ⟨e, he⟩ := attain (fun b => mean f (a.step b) j)
    unfold damage
    rw [he, mul_neg, ← eval]
    exact le_loss (fun b => mean (d.table f r) (a.step b) j) e

/-- Any second family sees its own offset discounted by the first
remaining free mass. The two families can have different sizes. -/
theorem two_rounds {r : ℝ} (cap : r * d.mass ≤ 1) (s : ℝ) (i : I) (j : J) :
    a.table (d.table f r) s i j =
      (1 - r * d.mass) * (1 - s * a.mass) * f i j +
      r * d.offset f j + (1 - r * d.mass) * s * a.offset f j := by
  change (1 - s * a.mass) * d.table f r i j +
    s * (mean (d.table f r) a.reserve j - a.damage (d.table f r) j) = _
  rw [d.mean_table_signed, d.damage_table f a cap]
  unfold table offset mass
  ring

/-- With the same family in both rounds the free masses multiply. -/
theorem compose_table {r : ℝ} (cap : r * d.mass ≤ 1) (s : ℝ) :
    d.table (d.table f r) s = d.table f (r + (1 - r * d.mass) * s) := by
  funext i j
  rw [d.two_rounds f d cap]
  unfold table
  ring

/-- Order dependence is a translation independent of the label. -/
theorem order_effect {r s : ℝ} (cr : r * d.mass ≤ 1) (cs : s * a.mass ≤ 1)
    (i : I) (j : J) :
    a.table (d.table f r) s i j - d.table (a.table f s) r i j =
      r * s * (a.mass * d.offset f j - d.mass * a.offset f j) := by
  rw [d.two_rounds f a cr, a.two_rounds f d cs]
  ring

end Moves
#print axioms Moves.safe_iff
#print axioms Moves.robust_iff
#print axioms Moves.at_cap
#print axioms Moves.two_rounds
#print axioms Moves.compose_table
#print axioms Moves.order_effect
end Replication.Fiber

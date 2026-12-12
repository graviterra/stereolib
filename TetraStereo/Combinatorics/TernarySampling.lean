import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import TetraStereo.KernelOnly

/-! # Uniform sampling by independent ternary controls

Work in the direction space of a binary affine support, after translating
by a fixed word. All local contributions take values in that space.
A control with fewer than three settings can repeat an existing setting.
The weights may vanish. No rationality or equal-weight hypothesis is used.
-/

namespace TetraStereo.Combinatorics.TernarySampling

noncomputable section

abbrev Bit := ZMod 2
abbrev Slot := Fin 3

/-- The two signs of a parity character. -/
def sign (x : Bit) : ℝ := if x = 0 then 1 else -1

private theorem bit_cases : ∀ x : Bit, x = 0 ∨ x = 1 := by decide

private theorem sign_add (x y : Bit) : sign (x + y) = sign x * sign y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    simp [sign, show (1 : Bit) + 1 = 0 by decide]

/-- A common pair separates *all* balanced binary tests on a three-point
distribution. Omit a slot whose weight differs from the sum of the other two. -/
theorem common_pair (p : Slot → ℝ) (total : ∑ j, p j = 1) :
    ∃ ab : Slot × Slot, ab.1 ≠ ab.2 ∧
      ∀ f : Slot → Bit, (∑ j, p j * sign (f j)) = 0 → f ab.1 ≠ f ab.2 := by
  rw [Fin.sum_univ_three] at total
  by_cases h : p 0 + p 1 = p 2
  · by_cases h' : p 0 + p 2 = p 1
    · refine ⟨(1, 2), by decide, fun f zero (same : f 1 = f 2) => ?_⟩
      rw [Fin.sum_univ_three, same] at zero
      unfold sign at zero
      split_ifs at zero <;> linarith
    · refine ⟨(0, 2), by decide, fun f zero (same : f 0 = f 2) => ?_⟩
      rw [Fin.sum_univ_three, same] at zero
      unfold sign at zero
      apply h'
      split_ifs at zero <;> linarith
  · refine ⟨(0, 1), by decide, fun f zero (same : f 0 = f 1) => ?_⟩
    rw [Fin.sum_univ_three, same] at zero
    unfold sign at zero
    apply h
    split_ifs at zero <;> linarith

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module Bit V]
variable (p : I → Slot → ℝ) (a : I → Slot → V)

/-- The zero-factor argument gives a spanning family of selected differences. -/
theorem spanning_pairs (total : ∀ i, ∑ j, p i j = 1)
    (vanish : ∀ φ : Module.Dual Bit V, φ ≠ 0 →
      (∏ i, ∑ j, p i j * sign (φ (a i j))) = 0) :
    ∃ pair : I → Slot × Slot, (∀ i, (pair i).1 ≠ (pair i).2) ∧
      Submodule.span Bit (Set.range fun i => a i (pair i).1 - a i (pair i).2) = ⊤ := by
  let pair := fun i => (common_pair (p i) (total i)).choose
  have good (i) := (common_pair (p i) (total i)).choose_spec
  refine ⟨pair, fun i => (good i).1, ?_⟩
  by_contra h
  obtain ⟨φ, ne, killed⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr h) inferInstance
  obtain ⟨i, _, zero⟩ := Finset.prod_eq_zero_iff.mp (vanish φ ne)
  have sep : φ (a i (pair i).1) ≠ φ (a i (pair i).2) :=
    (good i).2 (fun j => φ (a i j)) zero
  have eq : φ (a i (pair i).1 - a i (pair i).2) = 0 := by
    rw [← Submodule.mem_bot Bit, ← killed, Submodule.mem_map]
    exact ⟨_, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  rw [map_sub, sub_eq_zero] at eq
  exact sep eq

variable [Fintype V] [DecidableEq I]

/-- Uniform output distribution, expressed by equality of expectations of
all real-valued tests. The input measure is a product of local measures. -/
def Uniform : Prop :=
  ∀ g : V → ℝ,
    (∑ x : I → Slot, (∏ i, p i (x i)) * g (∑ i, a i (x i))) =
    (∑ v : V, g v) / Fintype.card V

private theorem sign_sum_zero (φ : Module.Dual Bit V) (ne : φ ≠ 0) :
    (∑ v, sign (φ v)) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
    by_contra! h
    exact ne (LinearMap.ext fun v => h v)
  have shift := Equiv.sum_comp (Equiv.addRight w) (fun v => sign (φ v))
  have sw : sign (φ w) = -1 := if_neg hw
  simp only [Equiv.coe_addRight, map_add, sign_add, sw, mul_neg_one, Finset.sum_neg_distrib] at shift
  linarith

private theorem sign_sum (x : I → Bit) :
    sign (∑ i, x i) = ∏ i, sign (x i) := by
  suffices ∀ s : Finset I, sign (∑ i ∈ s, x i) = ∏ i ∈ s, sign (x i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, sign_add, ih]

/-- Translation cancels each nonconstant parity character on the uniform
space. Product expansion factors the same expectation over the controls. -/
theorem uniform_vanish (uniform : Uniform p a) (φ : Module.Dual Bit V) (ne : φ ≠ 0) :
    (∏ i, ∑ j, p i j * sign (φ (a i j))) = 0 := by
  have h := uniform (fun v => sign (φ v))
  rw [sign_sum_zero φ ne, zero_div] at h
  rw [Fintype.prod_sum]
  simpa only [map_sum, sign_sum, Finset.prod_mul_distrib] using h

/-- The same control sites admit a binary restriction covering every word.
The two selected settings per control are chosen once for the whole support. -/
theorem binary_realization (total : ∀ i, ∑ j, p i j = 1) (uniform : Uniform p a) :
    ∃ pair : I → Slot × Slot, (∀ i, (pair i).1 ≠ (pair i).2) ∧
      ∀ v : V, ∃ b : I → Bool,
        (∑ i, a i (if b i then (pair i).1 else (pair i).2)) = v := by
  obtain ⟨pair, distinct, span⟩ := spanning_pairs p a total (uniform_vanish p a uniform)
  refine ⟨pair, distinct, fun v => ?_⟩
  let d := fun i => a i (pair i).1 - a i (pair i).2
  let offset := fun i => a i (pair i).2
  have mem : v - ∑ i, offset i ∈ Submodule.span Bit (Set.range d) := by
    rw [show Submodule.span Bit (Set.range d) = ⊤ from span]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Bit).mp mem
  refine ⟨fun i => decide (c i = 1), ?_⟩
  calc
    _ = ∑ i, (c i • d i + offset i) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases bit_cases (c i) with h | h <;> simp [h, d, offset]
    _ = v := by rw [Finset.sum_add_distrib, hc, sub_add_cancel]

end

end TetraStereo.Combinatorics.TernarySampling

assert_kernel_only TetraStereo.Combinatorics.TernarySampling.common_pair
assert_kernel_only TetraStereo.Combinatorics.TernarySampling.spanning_pairs
assert_kernel_only TetraStereo.Combinatorics.TernarySampling.uniform_vanish
assert_kernel_only TetraStereo.Combinatorics.TernarySampling.binary_realization

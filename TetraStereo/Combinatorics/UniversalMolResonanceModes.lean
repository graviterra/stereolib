import TetraStereo.Combinatorics.UniversalMolResonanceReconstruction

/-!
# The modes of the one-side marginal

In the common-sign model, the left strings maximizing the marginal
probability are exactly the common strings. They can be recognized
entirely from labelled two-site comparisons.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Rebuild
open Equiv Finset
noncomputable section
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]

def point (z x _w : I → Bool) : ℝ := if x = z then 1 else 0

theorem point_entry (A B : Perm I) (z : I → Bool) :
    entry A B (point z) = if z ∘ A = z ∘ B then 1/(2:ℝ)^Nat.card I else 0 := by
  rw [entry_eq,sum_eq_single z]
  · rw [← Nat.card_eq_fintype_card,Nat.card_fun,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    by_cases c : z ∘ A = z ∘ B <;> simp [point,c]
  · intro x _ ne
    simp [point,ne]
  simp

variable (P : T → Perm I) (a : T → ℝ)
    (ha : ∀ t u, 0 ≤ a t * a u) (live : ∃ t, a t ≠ 0)

omit [Fintype T] in
include ha in
theorem point_le (t u : T) (z : I → Bool) :
    a t * a u * entry (P t) (P u) (point z) ≤ a t * a u * entry (P t) (P u) allUp := by
  rw [point_entry,allUp_entry]
  apply mul_le_mul_of_nonneg_left _ (ha t u)
  split
  · exact le_rfl
  positivity

include ha live in
theorem mode (z : I → Bool) :
    (∀ x, many P a (point x) ≤ many P a (point z)) ↔ Shared P a z := by
  obtain ⟨b,hb⟩ := live
  have pos := gram_pos P a ha b b (mul_self_pos.mpr hb)
  have weak (x : I → Bool) (t : T) :
      (∑ u, a t * a u * entry (P t) (P u) (point x)) ≤
      (∑ u, a t * a u * entry (P t) (P u) allUp) :=
    sum_le_sum fun u _ => point_le P a ha t u x
  constructor
  · intro max t u ht hu
    have h : many P a allUp ≤ many P a (point z) := max (fun _ => true)
    unfold many at h
    have eq := le_antisymm (sum_le_sum (fun i _ => weak z i))
      ((div_le_div_iff_of_pos_right pos).mp h)
    have row := (sum_eq_sum_iff_of_le (fun i _ => weak z i)).mp eq t (mem_univ _)
    have cell := (sum_eq_sum_iff_of_le (fun j _ => point_le P a ha t j z)).mp row u (mem_univ _)
    have hit := mul_left_cancel₀ (mul_ne_zero ht hu) cell
    rw [point_entry,allUp_entry] at hit
    by_contra ne
    rw [if_neg ne] at hit
    exact (ne_of_gt (by positivity)) hit.symm
  intro shared x
  have cell (t u : T) :
      a t * a u * entry (P t) (P u) (point z) = a t * a u * entry (P t) (P u) allUp := by
    by_cases ht : a t = 0
    · simp [ht]
    by_cases hu : a u = 0
    · simp [hu]
    rw [point_entry,if_pos (shared t u ht hu),allUp_entry]
  unfold many
  simp_rw [cell]
  exact (div_le_div_iff_of_pos_right pos).mpr (sum_le_sum fun i _ => weak x i)

include ha live in
theorem recover_modes (z : I → Bool) :
    (∀ x, many P a (point x) ≤ many P a (point z)) ↔ Recovered P a z :=
  (mode P a ha live z).trans (reconstruction P a ha live z)

assert_kernel_only point_entry
assert_kernel_only point_le
assert_kernel_only mode
assert_kernel_only recover_modes
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Rebuild

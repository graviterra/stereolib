import TetraStereo.Combinatorics.UniversalMolResonanceModes
import TetraStereo.Combinatorics.UniversalMolValenceSpinPanel

/-!
# From the amplitude vector to a graph-local test for every left mode

The only state data the filter needs are strict comparison bits on
the queried pairs. The theorem identifies its output with the modes
of a sum of squared amplitudes, without a uniqueness assumption on
the expansion of the vector in matching states.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Rebuild
open Equiv Finset
noncomputable section
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (P : T → Perm I) (a : T → ℝ)

def wave (z w : I → Bool) := ∑ t, a t * amp (P t) z w

def weight (ψ : (I → Bool) → (I → Bool) → ℝ) (f : (I → Bool) → (I → Bool) → ℝ) :=
  ∑ z, ∑ w, ψ z w ^ 2 * f z w

def expectation (ψ : (I → Bool) → (I → Bool) → ℝ) (f : (I → Bool) → (I → Bool) → ℝ) :=
  weight ψ f / weight ψ (fun _ _ => 1)

private theorem exchange {X Y : Type*} [Fintype X] [Fintype Y] (g : T → T → X → Y → ℝ) :
    (∑ t, ∑ u, ∑ x, ∑ y, g t u x y) = ∑ x, ∑ y, ∑ t, ∑ u, g t u x y := by
  have step (t : T) : (∑ u, ∑ x, ∑ y, g t u x y) = ∑ x, ∑ y, ∑ u, g t u x y := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [step]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem weighted (f : (I → Bool) → (I → Bool) → ℝ) :
    (∑ t, ∑ u, a t * a u * entry (P t) (P u) f) =
    weight (wave P a) f / Fintype.card (I → Bool) := by
  simp only [entry,← mul_div_assoc,← sum_div,mul_sum]
  unfold weight
  congr 1
  rw [exchange]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  simp only [wave,pow_two,sum_mul,mul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  ring

theorem born (f : (I → Bool) → (I → Bool) → ℝ) :
    many P a f = expectation (wave P a) f := by
  rw [many,gram,weighted]
  unfold overlap
  rw [weighted,expectation,div_div_div_cancel_right₀ (by positivity :
    (Fintype.card (I → Bool) : ℝ) ≠ 0)]

theorem modes (ha : ∀ t u, 0 ≤ a t * a u) (live : ∃ t, a t ≠ 0) (z : I → Bool) :
    Shared P a z ↔ ∀ x, (∑ w, wave P a x w ^ 2) ≤ ∑ w, wave P a z w ^ 2 := by
  obtain ⟨b,hb⟩ := live
  have pos := gram_pos P a ha b b (mul_self_pos.mpr hb)
  unfold gram overlap at pos
  rw [weighted] at pos
  have d := (div_pos_iff_of_pos_right (by positivity :
    (0:ℝ) < Fintype.card (I → Bool))).mp pos
  rw [← mode P a ha ⟨b,hb⟩ z]
  simp only [born,expectation,div_le_div_iff_of_pos_right d]
  have hit (x : I → Bool) : weight (wave P a) (point x) = ∑ w, wave P a x w ^ 2 := by
    rw [weight,sum_eq_single x]
    · simp [point]
    · intro y _ ne
      simp [point,ne]
    simp
  simp only [hit]

open Valence
theorem decode_modes {n : ℕ} {src : String} (Q : T → Perm (Fin n))
    (ha : ∀ t u, 0 ≤ a t * a u) (live : ∃ t, a t ≠ 0)
    (matched : ∀ t, a t ≠ 0 → SpinSource.Matches src (Q t))
    (below : Fin n → Fin n → Bool)
    (exactBits : ∀ j k, (j,k) ∈ SpinSource.panel src n →
      (below j k = true ↔ expectation (wave Q a) (differing j k) < 1/2))
    (z : Fin n → Bool) :
    SpinSource.accepts (SpinSource.panel src n) below z = true ↔
      ∀ x, (∑ w, wave Q a x w ^ 2) ≤ ∑ w, wave Q a z w ^ 2 := by
  simp_rw [← born] at exactBits
  exact (SpinSource.decode Q a ha live matched below exactBits z).trans (modes Q a ha live z)

assert_kernel_only weighted
assert_kernel_only born
assert_kernel_only modes
assert_kernel_only decode_modes
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Rebuild

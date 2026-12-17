import TetraStereo.Combinatorics.UniversalMolResonanceReadMany

/-!
# Reconstruct the common left configurations from two-site readings

Only the strict side of the exact threshold matters. The entries of the
normalized common-sign sum are readings of *one* state, indexed by sites,
not scalar overlaps indexed by pairs of contributors. The result identifies
the shared left configurations, without identifying individual matchings.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Rebuild
open Equiv Finset

noncomputable section
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (P : T → Perm I) (a : T → ℝ)

/-- Exactly the left strings that induce the same right string under
every active matching (in the complemented right-bit convention). -/
def Shared (z : I → Bool) : Prop :=
  ∀ t u, a t ≠ 0 → a u ≠ 0 → z ∘ P t = z ∘ P u

/-- Impose equality at every pair with sub-half mismatch probability. -/
def Recovered (z : I → Bool) : Prop :=
  ∀ j k, many P a (differing j k) < 1/2 → z j = z k

/-- If a common string separates two sites, their mismatch stays
at one half, even for mixed signs provided the mass is nonzero. -/
theorem half_of_shared (mass : gram P a ≠ 0) {z : I → Bool} (common : Shared P a z)
    {j k : I} (ne : z j ≠ z k) : many P a (differing j k) = 1/2 := by
  have step (t u : T) : a t * a u * entry (P t) (P u) (differing j k) =
        a t * a u * overlap (P t) (P u) * (1/2) := by
    by_cases x : a t = 0
    · simp [x]
    by_cases y : a u = 0
    · simp [y]
    rw [differing_eq _ _ _ _ z (common t u x y) ne,mul_assoc (a t * a u)]
  rw [many,div_eq_iff mass,mul_comm (1/2:ℝ),gram]
  simp only [sum_mul,step]

/-- Only compare sites that can be partners of the same right site.
A list of allowed bonds supplies such a panel before the active family is known. -/
theorem on_panel (ha : ∀ t u, 0 ≤ a t * a u) (live : ∃ t, a t ≠ 0)
    (ask : I → I → Prop)
    (covers : ∀ t u, a t ≠ 0 → a u ≠ 0 → ∀ i, P t i ≠ P u i → ask (P t i) (P u i))
    (z : I → Bool) :
    Shared P a z ↔ ∀ j k, ask j k → many P a (differing j k) < 1/2 → z j = z k := by
  obtain ⟨b,hb⟩ := live
  have pos := gram_pos P a ha b b (mul_self_pos.mpr hb)
  constructor
  · intro common j k _ h
    by_contra ne
    exact ne_of_lt h (half_of_shared P a pos.ne' common ne)
  intro recov t u ht hu
  funext i
  change z (P t i) = z (P u i)
  by_cases eq : P t i = P u i
  · rw [eq]
  have act := lt_of_le_of_ne (ha t u) (Ne.symm (mul_ne_zero ht hu))
  have lt := pair_separates_many P a ha t u act i eq (fun _ : Unit => P t) (fun _ => 1) (by simp)
  exact recov _ _ (covers t u ht hu i eq) (by simpa [baseline _ _ _ eq] using lt)

theorem reconstruction (ha : ∀ t u, 0 ≤ a t * a u) (live : ∃ t, a t ≠ 0)
    (z : I → Bool) : Shared P a z ↔ Recovered P a z := by
  simpa only [Recovered,true_implies] using
    on_panel P a ha live (fun _ _ => True) (by intros; trivial) z

theorem same_support {U : Type*} [Fintype U] (Q : U → Perm I) (b : U → ℝ)
    (ha : ∀ t u, 0 ≤ a t * a u) (la : ∃ t, a t ≠ 0)
    (hb : ∀ t u, 0 ≤ b t * b u) (lb : ∃ t, b t ≠ 0)
    (h : ∀ j k, many P a (differing j k) < 1/2 ↔ many Q b (differing j k) < 1/2)
    (z : I → Bool) : Shared P a z ↔ Shared Q b z := by
  rw [reconstruction P a ha la, reconstruction Q b hb lb]
  simp only [Recovered,h]

assert_kernel_only half_of_shared
assert_kernel_only on_panel
assert_kernel_only reconstruction
assert_kernel_only same_support
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Rebuild

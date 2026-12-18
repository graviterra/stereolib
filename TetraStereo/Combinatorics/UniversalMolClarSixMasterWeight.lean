import TetraStereo.Combinatorics.UniversalMolClarSixMasterBinary

/-! # One saving at weight two and two savings at weight three
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {n : ℕ}

theorem seeds (p : 2 ≤ alpha n) : ∃ T : Finset ℂ, T.card = 2*n-2 ∧ Seed n T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have v := alpha_le n
    rcases Nat.even_or_odd n with e|o
    · obtain ⟨r,l⟩ := e
      have d : n = 2*r := by omega
      obtain ⟨T,u,w⟩ := ih r (by omega) (by rwa [d,alpha_even] at p)
      obtain ⟨S,s,h⟩ := construct w (show 0 < n by omega) (by omega)
      exact seed_short (by omega) h (by omega)
    obtain ⟨r,l⟩ := o
    obtain ⟨T,u,w⟩ := seed_long r
    obtain ⟨S,s,h⟩ := construct w (show 0 < n by omega) (by omega)
    exact seed_short (by omega) h (by omega)

theorem odd_grow {r : ℕ} (p : 2 ≤ alpha r) :
    ∃ S : Finset ℂ, S.card = 2*(2*r+1)-3 ∧ Grow (2*r+1) S := by
  have v := alpha_le r
  obtain ⟨T,u,w⟩ := seeds p
  obtain ⟨S,s,h⟩ := construct w (show 0 < 2*r+1 by omega) le_rfl
  exact ⟨S,by omega,h⟩

theorem robust (p : 3 ≤ alpha n) : ∃ S, Robust n S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with e|o
    · obtain ⟨r,l⟩ := e
      have d : n = 2*r := by omega
      rw [d,alpha_even] at p
      have v := alpha_le r
      obtain ⟨S,w⟩ := ih r (by omega) p
      rw [d]
      exact doubles w (by omega)
    obtain ⟨r,l⟩ := o
    rw [l,alpha_odd] at p
    obtain ⟨S,s,h⟩ := odd_grow (r := r) (by omega)
    rw [l]
    exact h.robust (by omega) s

assert_kernel_only seeds
assert_kernel_only odd_grow
assert_kernel_only robust
end
end TetraStereo.Clar.Six.Master

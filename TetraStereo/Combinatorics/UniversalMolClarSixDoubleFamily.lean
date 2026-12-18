import TetraStereo.Combinatorics.UniversalMolClarSixDoubleStep

/-! # Three measurements saved from the generic count at degrees 4r+3
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {r : ℕ}

theorem first_supply (p : 2 ≤ alpha r) :
    ∃ T : Finset ℂ, ∃ d, T.card = 2*r-2 ∧ Supply r T d := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have v := alpha_le r
    rcases Nat.even_or_odd r with e|o
    · obtain ⟨m,t⟩ := e
      have a : r = 2*m := by omega
      obtain ⟨T,d,f,g⟩ := ih m (by omega) (by rwa [a,alpha_even] at p)
      obtain ⟨S,s,l⟩ := step (a := true) (n := r) g (by omega) (by omega) (fun _ => by omega)
      obtain ⟨U,b,u,w⟩ := l.supply (by omega)
      exact ⟨U,b,by omega,w⟩
    obtain ⟨m,t⟩ := o
    obtain ⟨T,d,f,g⟩ := long_supply m
    obtain ⟨S,s,l⟩ := step (a := true) (n := r) g (by omega) (by omega) (fun _ => by omega)
    obtain ⟨U,b,u,w⟩ := l.supply (by omega)
    exact ⟨U,b,by omega,w⟩

theorem second_supply (p : 2 ≤ alpha r) :
    ∃ T : Finset ℂ, ∃ d, T.card = 2*(2*r+1)-3 ∧ Supply (2*r+1) T d := by
  have v := alpha_le r
  obtain ⟨T,d,f,g⟩ := first_supply p
  obtain ⟨S,s,l⟩ := step (a := true) g le_rfl (by omega) (fun _ => by omega)
  obtain ⟨U,b,u,w⟩ := l.supply (by omega)
  exact ⟨U,b,by omega,w⟩

theorem family (p : 2 ≤ alpha r) :
    ∃ S : Finset ℂ, S.card = 2*(4*r+3)-4 ∧ Above S ∧ Flexible (4*r+3) S := by
  have v := alpha_le r
  obtain ⟨T,d,f,g⟩ := second_supply p
  obtain ⟨S,s,l⟩ := step (a := false) (n := 4*r+3) g (by omega) (by omega) (by simp)
  exact l.finish (by omega)

assert_kernel_only first_supply
assert_kernel_only second_supply
assert_kernel_only family
end
end TetraStereo.Clar.Six.Double

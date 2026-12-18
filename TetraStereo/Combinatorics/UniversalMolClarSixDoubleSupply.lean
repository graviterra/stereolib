import TetraStereo.Combinatorics.UniversalMolClarSixDoubleSubstitute

/-! # A lower-degree input list and a radius for the exceptional sizes
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {n : ℕ} {S T : Finset ℂ} {d : ℝ}

structure Supply (n : ℕ) (S : Finset ℂ) (d : ℝ) : Prop where
  positive : 0 < d
  above : Above S
  gen : Generic S
  size : 2*n ≤ S.card+3
  near : S.card+1 < 2*n → Nearby n S d

theorem long_supply (n : ℕ) :
    ∃ S : Finset ℂ, ∃ d, S.card = 2*n-1 ∧ Supply n S d := by
  obtain ⟨S,e,a,g⟩ := start (2*n-1)
  exact ⟨S,1,e,one_pos,a,g,by omega,fun _ => by omega⟩

theorem Level.supply (h : Level n true S) (s : 2*n ≤ S.card+3) :
    ∃ T : Finset ℂ, ∃ d, T.card = S.card ∧ Supply n T d := by
  obtain ⟨T,e,g,p⟩ := h.general
  obtain ⟨d,v,b⟩ := p.radius
  exact ⟨T,d,e,v,p.above,g,by omega,fun _ => b⟩

theorem Supply.zero (w : Supply n S d) : ‖(0:ℂ)‖ < d := by
  simpa using w.positive

theorem Supply.level (w : Supply n S d) (h : S.card+1 < 2*n) : Level n true S :=
  ⟨w.above,fun T a l r e => safe_iff.mp (w.near h 0 0 w.zero w.zero T a l r e)⟩

theorem Supply.flex (w : Supply n S d) : Flexible n S := by
  rcases le_or_gt (2*n) (S.card+1) with p|p
  · exact w.gen.full p
  have m := w.level p
  refine short_flexible w.gen w.size m.top ?_
  exact fun T u a => (m.rule (l := true) (h := false) u a).left_lower

theorem Supply.lower (w : Supply n S d) (u : T ⊆ S) (b : S.card = T.card+1) :
    RealSection (n-1) T := by
  rcases le_or_gt (2*n) (S.card+1) with p|p
  · exact (w.gen.restrict u).separate (by omega)
  exact ((w.level p).rule (l := false) (h := true) u b.le).right_lower

assert_kernel_only Supply.flex
assert_kernel_only Supply.lower
end
end TetraStereo.Clar.Six.Double

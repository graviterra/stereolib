import TetraStereo.Combinatorics.FourLawXDeadline

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

theorem from_class (h : 4 ≤ (ones x).card → SingleClass x) :
    Wins x ∨ Wins (flip x) := by
  by_cases e : p = 2
  · subst p
    exact through_thirteen (by decide) x
  by_cases z : (ones x).card = 0
  · exact Or.inr (empty_flip x z)
  by_cases a : (ones x).card ≤ 4
  · exact Or.inl (four x (by omega) a)
  by_cases hi : (ones x).card < p
  · exact Or.inl (homogeneous ((Fact.out : p.Prime).odd_of_ne_two e)
      (h (by omega)) (by omega) hi)
  have eq : ones x = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,ZMod.card];omega)
  exact Or.inl (solid x (fun i =>
    (mem_filter.mp (show i ∈ ones x by rw [eq]; exact mem_univ _)).2))

variable {c r : ZMod p} {H : Subgroup (Dir p)}

theorem coset_win (h : Coset x c r H) : Wins x ∨ Wins (flip x) :=
  from_class (coset_class h)

theorem coset_six (h : Coset x c r H) (w : Word p) :
    parityCounts 6 x = parityCounts 6 w ↔ x ∈ views w :=
  identified x ((precise x).mpr (coset_win h)) w

theorem coset_amplifies (K : Projector x) (L : Projector (flip x))
    (h : Coset x c r H) :
    (∀ R : ℝ, ∃ j, R < joint K L j) ∧
    ∃ i, ∀ j ≥ i, joint K L j < joint K L (j+1) := by
  rcases dichotomy K L with d|d
  · exact False.elim (((precise x).mpr (coset_win h)).ne_empty d.2)
  exact ⟨d.2.1,d.2.2.1⟩

assert_kernel_only from_class
assert_kernel_only coset_win
assert_kernel_only coset_six
assert_kernel_only coset_amplifies
#print axioms coset_six
#print axioms coset_amplifies
end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction

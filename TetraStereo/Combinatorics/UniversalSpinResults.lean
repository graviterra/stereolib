import TetraStereo.Combinatorics.UniversalSpinGeneral
import TetraStereo.Combinatorics.UniversalSpinCrossing
import TetraStereo.Combinatorics.UniversalSpinMoments

/-!
# When does a spin return conceal a change of symmetry?

The general criterion applies to unitary actions of any group. For finite
groups there is a scalar test. For a weighted sum of site permutations even
these scalars can be recovered by counting cycles.

See docs/papers/spin-symmetry-return/README.md for scope and examples.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn
open Equiv Module LinearMap

variable {V G I D L : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Group G] [Fintype G]
    [Fintype I] [Fintype D] [Fintype L]
    {C : Module.End ℂ V} {R : G →* Module.End ℂ V}
    (a b d : Snapshot C R)

/-- Evaluate a concealed return entirely from scalar moments once
the spin labels are given. Any two accepted filters are sufficient. -/
theorem concealed_moments (s : ℂ)
    (ret : Returns C a.op b.op d.op s a.energy b.energy d.energy)
    {q r : Polynomial ℂ}
    (left : Admits (finrank ℂ V) (moments a.op) a.energy q)
    (right : Admits (finrank ℂ V) (moments d.op) d.energy r) :
    Concealed a b d s ↔ ∃ g,
      filtered (fun n => trace ℂ V (R g * a.op ^ n)) a.energy q ≠
      filtered (fun n => trace ℂ V (R g * d.op ^ n)) d.energy r := by
  classical
  rw [Concealed, and_iff_right ret, level_iff _ _ _ _ _ _ _ a.hermitian d.hermitian,
    not_forall]
  simp only [filtered_eq _ a.hermitian left, filtered_eq _ d.hermitian right]

/-- The return criterion on a common exchange graph. For different edge
sets take their union, padding missing terms with weight zero. The untwisted
criterion cycle_bottom_iff recovers ground energies from the same recursion. -/
theorem concealed_cycles (s : ℂ)
    (ret : Returns C a.op b.op d.op s a.energy b.energy d.energy)
    (B : Basis (I → D) ℂ V) (ρ : Perm I →* Module.End ℂ V)
    (act : ∀ g x, ρ g (B x) = B (x ∘ (g⁻¹ : Perm I)))
    (site : G → Perm I) (symm : ∀ g, R g = ρ (site g))
    (p : L → Perm I) (w v : L → ℂ)
    (ha : a.op = ∑ j, w j • ρ (p j)) (hd : d.op = ∑ j, v j • ρ (p j))
    {q r : Polynomial ℂ}
    (left : Admits (finrank ℂ V) (fun n => cycleMoment (Fintype.card D) w p n 1) a.energy q)
    (right : Admits (finrank ℂ V) (fun n => cycleMoment (Fintype.card D) v p n 1) d.energy r) :
    Concealed a b d s ↔ ∃ g,
      filtered (fun n => cycleMoment (Fintype.card D) w p n (site g)) a.energy q ≠
      filtered (fun n => cycleMoment (Fintype.card D) v p n (site g)) d.energy r := by
  rw [untwisted a.op B ρ act w p ha] at left
  rw [untwisted d.op B ρ act v p hd] at right
  rw [concealed_moments a b d s ret left right]
  simp only [symm, twisted_moment B ρ act w p a.op ha, twisted_moment B ρ act v p d.op hd]

assert_kernel_only concealed_cycles
assert_kernel_only concealed_moments
assert_kernel_only concealed_iff
assert_kernel_only concealed_unitary_iff
assert_kernel_only SpinCharacter.unitary_minmax
assert_kernel_only SpinCharacter.finite_checks
assert_kernel_only word_iff
assert_kernel_only SpinCrossing.forced_iff
assert_kernel_only SpinCrossing.hidden
assert_kernel_only cycle_bottom_iff
assert_kernel_only cycle_character

end TetraStereo.Combinatorics.SpinReturn

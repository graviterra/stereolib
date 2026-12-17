import TetraStereo.Combinatorics.UniversalMolResonanceReconstruction

/-!
# Different signed expansions of one six-spin state

Allow all nine bonds of an abstract complete bipartite pairing system.
This tests identifiability of a representation, independently of any
claim that such a system models an actual molecule.

Three binary spins always contain a repeated bit. Consequently the
even and odd permutations give the same multiplicity at each right
string. Moving two matchings across this identity preserves every
amplitude while changing the intersection of the contributors.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Signed
open Equiv Finset Rebuild
noncomputable section

abbrev Site := Fin 3
abbrev Bits := Site → Bool
abbrev Drawing := Perm Site
def cycle : Drawing := (swap 0 1).trans (swap 0 2)
def rotations : Fin 3 → Drawing := ![1,cycle,cycle.symm]
def reflections : Fin 3 → Drawing := ![swap 0 1,swap 0 2,swap 1 2]

theorem disjoint : ∀ i j, rotations i ≠ reflections j := by decide +kernel

def hits (P : Drawing) (z w : Bits) : ℕ := if w = z ∘ P then 1 else 0

set_option maxHeartbeats 2000000 in
theorem multiplicities : ∀ z w : Bits,
    (∑ i, hits (rotations i) z w) = ∑ i, hits (reflections i) z w := by
  decide +kernel

theorem positive_identity (z w : Bits) :
    (∑ i, amp (rotations i) z w) = ∑ i, amp (reflections i) z w := by
  have factor (P : Drawing) :
      amp P z w = (hits P z w : ℝ) * (-1 : ℝ) ^ (univ.filter fun i => z i).card := by
    by_cases e : w = z ∘ P <;> simp [amp,hits,e]
  simp_rw [factor,← sum_mul,← Nat.cast_sum,multiplicities z w]

def five : Fin 5 → Drawing :=
  ![reflections 0,reflections 1,reflections 2,cycle,cycle.symm]

theorem five_distinct :
    (∀ i j, five i = five j → i = j) ∧ (∀ i, five i ≠ 1) := by
  decide +kernel

def signs : Fin 5 → ℝ := ![1,1,1,-1,-1]
def single : Fin 1 → Drawing := fun _ => 1

def state {n : ℕ} (P : Fin n → Drawing) (a : Fin n → ℝ) (z w : Bits) : ℝ :=
  ∑ i, a i * amp (P i) z w

theorem positive_nonzero : state rotations (fun _ => 1) ≠ 0 := by
  intro h
  have bad := congrFun (congrFun h (fun _ => false)) (fun _ => false)
  norm_num [state,amp,Function.comp_def] at bad

theorem signed_identity : state five signs = state single (fun _ => 1) := by
  funext z w
  have eq := positive_identity z w
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at eq
  change amp 1 z w + amp cycle z w + amp cycle.symm z w = _ at eq
  simp only [state,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change 1 * amp (reflections 0) z w + (1 * amp (reflections 1) z w +
    (1 * amp (reflections 2) z w + (-1 * amp cycle z w + -1 * amp cycle.symm z w))) =
    1 * amp 1 z w
  linarith only [eq]

theorem nonzero : state single (fun _ => 1) ≠ 0 := by
  intro h
  have bad := congrFun (congrFun h (fun _ => false)) (fun _ => false)
  simp [state,single,amp] at bad

theorem single_shared (z : Bits) : Shared single (fun _ => 1) z :=
  fun _ _ _ _ => rfl

theorem five_shared (z : Bits) : Shared five signs z ↔ ∀ i, z i = z 0 := by
  constructor
  · intro h
    have eq := h 0 2 (show (1:ℝ) ≠ 0 from one_ne_zero) (show (1:ℝ) ≠ 0 from one_ne_zero)
    have first : z 1 = z 0 := congrFun eq 0
    have last : z 2 = z 0 := (congrFun eq 1).symm
    exact (show ∀ z : Bits, z 1 = z 0 → z 2 = z 0 → ∀ i, z i = z 0 by decide +kernel)
      z first last
  intro h i j _ _
  funext k
  exact (h _).trans (h _).symm

/-- Even the full nonzero amplitude vector cannot determine the common
strings when signed real expansions of arbitrary length are admitted. -/
theorem no_decoder :
    ¬ ∃ f : (Bits → Bits → ℝ) → Bits → Prop,
      ∀ (n : ℕ) (P : Fin n → Drawing) (a : Fin n → ℝ), state P a ≠ 0 →
        ∀ z, f (state P a) z ↔ Shared P a z := by
  rintro ⟨f,h⟩
  let z : Bits := fun i => decide (i = 0)
  have a := (h 1 single (fun _ => 1) nonzero z).mpr (single_shared z)
  have b := h 5 five signs (signed_identity.symm ▸ nonzero) z
  rw [signed_identity,five_shared] at b
  exact (show z 1 ≠ z 0 by decide) (b.mp a 1)

assert_kernel_only disjoint
assert_kernel_only multiplicities
assert_kernel_only positive_identity
assert_kernel_only five_distinct
assert_kernel_only positive_nonzero
assert_kernel_only signed_identity
assert_kernel_only nonzero
assert_kernel_only single_shared
assert_kernel_only five_shared
assert_kernel_only no_decoder

end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Signed

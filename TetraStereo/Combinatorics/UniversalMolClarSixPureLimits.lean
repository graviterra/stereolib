import TetraStereo.Combinatorics.UniversalMolClarSixPureLift

/-! # The bidirectional five/six gap persists with two complex pure states

Here the reduced matrices are those of the real part in the
computational basis. The complexification need not preserve
the discarded odd-Y moments.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Quantum Inertia Quantum.Ranks Support Extension
open scoped Classical
noncomputable section

def FromReal (t : ℕ) :=
  ∀ f g : State → ℂ, Drawn G.edge (vector f) → Drawn G.edge (vector g) →
    energy (vector f) = 1 → energy (vector g) = 1 → WithReal t (vector f) (vector g) →
    Products (vector f) (vector g)

def FromXZ (t : ℕ) :=
  ∀ f g : State → ℂ, Drawn G.edge (vector f) → Drawn G.edge (vector g) →
    energy (vector f) = 1 → energy (vector g) = 1 → Products (vector f) (vector g) →
    WithReal t (vector f) (vector g)

def LowXZ (t : ℕ) :=
  ∀ f g : State → ℂ, Drawn G.edge (vector f) → Drawn G.edge (vector g) →
    energy (vector f) = 1 → energy (vector g) = 1 → SameZ (vector f) (vector g) →
    Restricted t (vector f) (vector g) → Products (vector f) (vector g)

theorem from_real (t : ℕ) : FromReal t ↔ 6 ≤ t := by
  constructor
  · intro ok
    by_contra l
    obtain ⟨a,b,h,k,n,m,z,f,d⟩ := short_failure
    have e : Products (complexify shortM) (complexify shortN) := by
      apply ok _ _ (complexify_drawn h) (complexify_drawn k)
        ((same_energy (complexify_z a)).trans n) ((same_energy (complexify_z b)).trans m)
      refine ⟨fun x => (complexify_z a x).trans ((z x).trans (complexify_z b x).symm),?_⟩
      exact (complexify_low a b t).mpr fun S p => f S (by omega)
    exact d ((complexify_products a b).mp e)
  intro n _ _ a b
  exact (real_enough t).mpr n _ _ a b

theorem from_xz (t : ℕ) : FromXZ t ↔ t ≤ 5 := by
  constructor
  · intro ok
    by_contra n
    obtain ⟨a,b,h,k,l,m,p,_,d⟩ := box_example
    have e : WithReal t (complexify box.linked) (complexify box.swap.linked) :=
      ok _ _ (complexify_drawn h) (complexify_drawn k)
        ((same_energy (complexify_z a)).trans l) ((same_energy (complexify_z b)).trans m)
        ((complexify_products a b).mpr p)
    exact d fun S j => (complexify_low a b t).mp e.2 S (by omega)
  intro n _ _ a b
  exact (real_recovered t).mpr n _ _ a b

theorem low_xz (t : ℕ) : LowXZ t ↔ 6 ≤ t := by
  constructor
  · intro h
    apply (from_real t).mp
    intro f g a b n m k
    refine h _ _ a b n m k.1 fun w r l => ?_
    rw [←real_part_test (vector f) r,←real_part_test (vector g) r]
    exact up_to_iff.mp k.2 w l
  intro n f g a b _ _ z w
  refine (extra_iff a b).mpr ⟨z,fun j => w _ (extra_real j) ?_⟩
  rw [extra_weight]
  split <;> omega

assert_kernel_only from_real
assert_kernel_only from_xz
assert_kernel_only low_xz
end
end TetraStereo.Clar.Patch50.Rigidity

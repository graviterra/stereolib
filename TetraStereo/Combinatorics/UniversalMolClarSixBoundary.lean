import TetraStereo.Combinatorics.UniversalMolClarSixTwoColumns

/-! # The bidirectional five/six boundary

With full Z as baseline, the real-part reductions of order five
are strictly weaker than the entire X/Z data set. The real-part
reductions of order six are strictly stronger. Both failures
already occur with two real columns per mixture.
-/
namespace TetraStereo.Clar
open Six Quantum Inertia Quantum.Ranks
open scoped Classical
noncomputable section

theorem Six.RealColumns.density {H : Type*} {r : ℕ} {A : Ens H r} (h : RealColumns A) :
    RealDensity A := by
  intro x y
  rw [←gram_bar,gram_conj,h.symmetric]

namespace Patch50
open Cell Extension

def WithReal (t : ℕ) {r s : ℕ} (A : Ens Space r) (B : Ens Space s) :=
  SameZ A B ∧ UpTo t (realPart A) (realPart B)

def RealEnough (t : ℕ) :=
  ∀ {r s : ℕ} (A : Ens Space r) (B : Ens Space s),
    Support.Drawn G.edge A → Support.Drawn G.edge B → energy A = 1 → energy B = 1 →
    WithReal t A B → Products A B

def RealRecovered (t : ℕ) :=
  ∀ {r s : ℕ} (A : Ens Space r) (B : Ens Space s),
    Support.Drawn G.edge A → Support.Drawn G.edge B → energy A = 1 → energy B = 1 →
    Products A B → WithReal t A B

theorem real_injective {r s : ℕ} {A : Ens Space r} {B : Ens Space s}
    (a : RealColumns A) (b : RealColumns B) (t : ℕ) :
    UpTo t (realPart A) (realPart B) ↔ UpTo t A B := by
  rw [up_to_iff,up_to_iff]
  simp only [Quantum.read,real_iff_part.mp a.density,real_iff_part.mp b.density]

theorem real_enough (t : ℕ) : RealEnough t ↔ 6 ≤ t := by
  constructor
  · intro ok
    by_contra l
    obtain ⟨a,b,h,k,n,m,z,f,d⟩ := short_failure
    exact d (ok _ _ h k n m ⟨z,(real_injective a b t).mpr (fun S p => f S (by omega))⟩)
  intro l _ _ A B ha hb _ _ given
  apply (extra_iff ha hb).mpr
  refine ⟨given.1,fun i => ?_⟩
  rw [←real_part_test A (extra_real i),←real_part_test B (extra_real i)]
  exact up_to_iff.mp given.2 _ (by rw [extra_weight];split <;> omega)

theorem real_recovered (t : ℕ) : RealRecovered t ↔ t ≤ 5 := by
  constructor
  · intro ok
    by_contra l
    obtain ⟨a,b,h,k,n,m,p,_,d⟩ := box_example
    have u := (real_injective a b t).mp (ok _ _ h k n m p).2
    exact d fun S q => u S (by omega)
  intro l _ _ _ _ ha hb _ _ p
  refine ⟨((extra_iff ha hb).mp p).1,?_⟩
  apply (low_part_iff (invariant_of_drawn ha) (invariant_of_drawn hb) l).mpr
  exact fun w h _ => products_iff.mp p w h

assert_kernel_only real_enough
assert_kernel_only real_recovered
end Patch50
end
end TetraStereo.Clar

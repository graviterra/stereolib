import TetraStereo.Combinatorics.UniversalMolClarSixSeparation

/-! # Sharp marginal order after full Z on the fifty-site patch

The lower example uses four real ensemble columns per density.
It agrees on the full physical Z distribution and on arbitrary
five-site reductions, including all Pauli-Y information. A product
of two X and four Z letters separates the two densities.
-/
namespace TetraStereo.Clar.Patch50
open Six Quantum
open scoped Classical
noncomputable section

namespace Extension

theorem first_ok :
    (inclusion.extend core u).Legal G.edge ∧ (inclusion.extend core u).Overlap :=
  (first.certify two_holes (pairs_ok 36)).imp_right And.left

theorem second_ok :
    (inclusion.extend core v).Legal G.edge ∧ (inclusion.extend core v).Overlap :=
  (second.certify two_holes (pairs_ok 38)).imp_right And.left

theorem overlap : core.Overlap := inclusion.overlap_of_extension first_ok.2

theorem support_M : Support.Drawn G.edge M :=
  inclusion.mixture_drawn first_ok.1 second_ok.1

theorem support_N : Support.Drawn G.edge N :=
  inclusion.mixture_drawn (D := core.swap) first_ok.1.swap second_ok.1.swap

theorem norm_M : energy M = 1 := inclusion.mixture_energy first_ok.2 second_ok.2

theorem norm_N : energy N = 1 :=
  inclusion.mixture_energy (D := core.swap) first_ok.2.swap second_ok.2.swap

theorem same_z : SameZ M N := inclusion.mixture_same first_ok.2 second_ok.2

theorem agree_five : UpTo 5 M N := inclusion.agree_five legal overlap u v

theorem failure :
    RealColumns M ∧ RealColumns N ∧ Support.Drawn G.edge M ∧ Support.Drawn G.edge N ∧
    energy M = 1 ∧ energy N = 1 ∧ SameZ M N ∧ UpTo 5 M N ∧ ¬ Products M N :=
  ⟨inclusion.mixture_real _ _ _,inclusion.mixture_real _ _ _,support_M,support_N,norm_M,norm_N,
    same_z,agree_five,different⟩

end Extension

def AfterZ (n : ℕ) :=
  ∀ {r s : ℕ} (A : Ens (Bits Idx) r) (B : Ens (Bits Idx) s),
    Support.Drawn G.edge A → Support.Drawn G.edge B → energy A = 1 → energy B = 1 →
    SameZ A B → UpTo n A B → Products A B

theorem six_sharp (n : ℕ) : AfterZ n ↔ 6 ≤ n := by
  constructor
  · intro h
    by_contra small
    apply Extension.different
    apply h _ _ Extension.support_M Extension.support_N Extension.norm_M Extension.norm_N
      Extension.same_z
    exact fun S k => Extension.agree_five S (by omega)
  intro hn _ _ _ _ a b _ _ z h
  exact six_suffice a b z fun S k => h S (k.trans hn)

assert_kernel_only Extension.failure
assert_kernel_only six_sharp
end
end TetraStereo.Clar.Patch50

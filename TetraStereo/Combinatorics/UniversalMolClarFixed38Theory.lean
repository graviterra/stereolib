import TetraStereo.Combinatorics.UniversalMolClarMenu38
import TetraStereo.Combinatorics.UniversalMolClarFixed38
import TetraStereo.Combinatorics.UniversalMolClarOneSetting

/-! # One fixed product basis on 38 sites

The outcomes with indices 0 through 4837 suffice at trace one.
Retaining one more recovers the unknown scale of postselected data.
-/
namespace TetraStereo.Clar.Patch38
open Packed Stripe Columns Finset MvPolynomial
open scoped Classical
noncomputable section

def joint (j : ℕ) : Event Idx :=
  ⟨mixed positiveRows bothX j,grid_mixed _ _ _ ,[],by simp,by simp⟩

theorem fixed_setting (j : ℕ) (i : Sites Idx) :
    (joint j).y i = 0 ↔ (i = .inr 0 ∨ i = .inr 2) := by
  change mixed positiveRows bothX j i = 0 ↔ _
  cases i <;> simp [mixed,bothX,spin] <;> split_ifs <;> simp_all <;> tauto

theorem fixed_cost (j : ℕ) : (joint j).cost = 2 :=
  (weight_mixed positiveRows bothX j).trans (by decide +kernel)

theorem fixed_complete :
    Complete G.edge (fun j : Fin 4838 => (joint j.val).probability) :=
  fixedRank.complete (n := 4838) count.le chart (T := fun i => joint i.val)
    (fun _ => rfl) (fun _ => rfl)

theorem fixed_ratios {f g : Form} (hf : PhysicalData G.edge f) (hg : PhysicalData G.edge g)
    (c : ℝ) (equal : ∀ i : Fin 4839, (joint i.val).probability f = c * (joint i.val).probability g) :
    c = 1 ∧ f = g :=
  fixedRank.ratios count.le (T := fun i => joint i.val) (fun _ => rfl) (fun _ => rfl) hf hg c equal

assert_kernel_only fixed_setting
assert_kernel_only fixed_cost
assert_kernel_only fixed_complete
assert_kernel_only fixed_ratios
end
end TetraStereo.Clar.Patch38

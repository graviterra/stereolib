import TetraStereo.Combinatorics.UniversalMolClarMenu50
import TetraStereo.Combinatorics.UniversalMolClarFixed50Rank
import TetraStereo.Combinatorics.UniversalMolClarOneSetting
import TetraStereo.Combinatorics.UniversalMolClarRepair38

/-! # One fixed product basis on 50 sites

The outcomes with indices 0 through 90084 suffice at trace one.
Retaining one more recovers the unknown scale of postselected data.
-/
namespace TetraStereo.Clar.Patch50
open Packed Stripe Columns Finset MvPolynomial
open scoped Classical
noncomputable section

def joint (j : ℕ) : Event Idx :=
  ⟨mixed positiveRows bothX j,grid_mixed _ _ _ ,[],by simp,by simp⟩

theorem fixed_setting (j : ℕ) (i : Sites Idx) :
    (joint j).y i = 0 ↔ (i = .inr 12 ∨ i = .inr 19) := by
  change mixed positiveRows bothX j i = 0 ↔ _
  cases i <;> simp [mixed,bothX,spin] <;> split_ifs <;> simp_all <;> tauto

theorem fixed_cost (j : ℕ) : (joint j).cost = 2 :=
  (weight_mixed positiveRows bothX j).trans (by decide +kernel)

theorem fixed_complete :
    Complete G.edge (fun j : Fin 90085 => (joint j.val).probability) :=
  fixedRank.complete (n := 90085) count.le chart (T := fun i => joint i.val)
    (fun _ => rfl) (fun _ => rfl)

theorem fixed_ratios {f g : Form} (hf : PhysicalData G.edge f) (hg : PhysicalData G.edge g)
    (c : ℝ) (equal : ∀ i : Fin 90086, (joint i.val).probability f = c * (joint i.val).probability g) :
    c = 1 ∧ f = g :=
  fixedRank.ratios count.le (T := fun i => joint i.val) (fun _ => rfl) (fun _ => rfl) hf hg c equal

assert_kernel_only fixed_setting
assert_kernel_only fixed_cost
assert_kernel_only fixed_complete
assert_kernel_only fixed_ratios

theorem optimal {n : ℕ} : Budget G.edge n ↔ 2 ≤ n := by
  constructor
  · intro sufficient
    by_contra! few
    have h := needed (T := Empty) (L := fun _ => 0)
      (fun _ _ hf hg obs _ => sufficient _ _ hf hg fun w hw =>
        (one_iff hf hg).mpr obs w (hw.trans (by omega)))
    simp at h
  intro k f g hf hg obs
  exact fixed_complete _ _ hf hg fun j => obs _ ((fixed_cost j.val).le.trans k)

assert_kernel_only optimal
end
end TetraStereo.Clar.Patch50

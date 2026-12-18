import TetraStereo.Combinatorics.UniversalMolClarPhysicalFixed38
import TetraStereo.Combinatorics.UniversalMolClarFixed50Theory

/-! # A minimal panel in one laboratory setting on 50 spins

Use X at R12,R19 with both physical signs positive. The ratio
theorem allows a common unknown scale across the retained events.
-/
namespace TetraStereo.Clar.Physical
open Quantum Product Patch50
open scoped Classical ComplexConjugate
noncomputable section

theorem optimal50 {n : ℕ} : Budget G.edge n ↔ 2 ≤ n :=
  (budget_iff Patch50.chart).trans Patch50.optimal

def fixed50 (k : ℕ) : Obs (Bits Idx) :=
  effect (setting (rightPair 12 19) (outcome (Patch50.joint k)))

theorem positive50 (k : ℕ) :
    outcome (Patch50.joint k) (.inr 12) = false ∧ outcome (Patch50.joint k) (.inr 19) = false :=
  pair_positive rfl (Patch50.fixed_setting k)

theorem fixed_complete50 : Complete G.edge (fun k : Fin 90085 => fixed50 k.val) :=
  (translated Patch50.chart (L := fun k : Fin 90085 => fixed50 k.val)
    (F := fun k => (Patch50.joint k.val).probability)
    (fun _ A k => pair_read (Patch50.fixed_setting k.val) A)).mpr Patch50.fixed_complete

theorem fixed_scale50 {a b : ℕ} {A : Ens (Bits Idx) a} {B : Ens (Bits Idx) b}
    (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1) (c : ℝ)
    (k : ∀ i : Fin 90086, read A (fixed50 i.val) = (c:ℂ) * read B (fixed50 i.val)) :
    c = 1 ∧ Tables A B := by
  rw [tables_iff Patch50.chart ha ma hb mb]
  apply Patch50.fixed_ratios (represented ha ma) (represented hb mb) c
  intro i
  have e := k i
  rwa [fixed50,pair_read (Patch50.fixed_setting _),pair_read (Patch50.fixed_setting _),
    ←Complex.ofReal_mul,Complex.ofReal_inj] at e

assert_kernel_only optimal50
assert_kernel_only positive50
assert_kernel_only fixed_complete50
assert_kernel_only fixed_scale50
end
end TetraStereo.Clar.Physical

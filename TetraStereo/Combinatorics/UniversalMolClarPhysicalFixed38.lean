import TetraStereo.Combinatorics.UniversalMolClarPhysicalMenu38
import TetraStereo.Combinatorics.UniversalMolClarFixed38Theory

/-! # A minimal panel inside a single laboratory setting

In the 38-spin patch use X at R0,R2. Every retained event uses
the positive physical result on both of those spins.
-/
namespace TetraStereo.Clar.Physical
open Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I]

def rightPair (i j : I) : Bits I := fun k => decide (k = .inr i ∨ k = .inr j)

theorem pair_axes {w : Stripe.Event I} {i j : I}
    (h : ∀ k, w.y k = 0 ↔ (k = .inr i ∨ k = .inr j)) : axes w = rightPair i j := by
  funext k
  simp [axes,rightPair,h]

theorem pair_positive {w : Stripe.Event I} {i j : I} (p : w.neg = [])
    (h : ∀ k, w.y k = 0 ↔ (k = .inr i ∨ k = .inr j)) :
    outcome w (.inr i) = false ∧ outcome w (.inr j) = false := by
  simp [outcome,label,pair_axes h,rightPair,swapLabel,Support.leftSide,p]

variable [Fintype I]

theorem pair_read {w : Stripe.Event I} {i j : I}
    (h : ∀ k, w.y k = 0 ↔ (k = .inr i ∨ k = .inr j))
    {r : ℕ} (A : Ens (Bits I) r) :
    read A (effect (setting (rightPair i j) (outcome w))) = (w.probability (portrait A) : ℂ) := by
  rw [←pair_axes h,event]

open Patch38

def fixed38 (k : ℕ) : Obs (Bits Idx) :=
  effect (setting (rightPair 0 2) (outcome (Patch38.joint k)))

theorem positive38 (k : ℕ) :
    outcome (Patch38.joint k) (.inr 0) = false ∧ outcome (Patch38.joint k) (.inr 2) = false :=
  pair_positive rfl (Patch38.fixed_setting k)

theorem fixed_complete38 : Complete G.edge (fun k : Fin 4838 => fixed38 k.val) :=
  (translated Patch38.chart (L := fun k : Fin 4838 => fixed38 k.val)
    (F := fun k => (Patch38.joint k.val).probability)
    (fun _ A k => pair_read (Patch38.fixed_setting k.val) A)).mpr Patch38.fixed_complete

theorem fixed_scale38 {a b : ℕ} {A : Ens (Bits Idx) a} {B : Ens (Bits Idx) b}
    (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1) (c : ℝ)
    (k : ∀ i : Fin 4839, read A (fixed38 i.val) = (c:ℂ) * read B (fixed38 i.val)) :
    c = 1 ∧ Tables A B := by
  rw [tables_iff Patch38.chart ha ma hb mb]
  apply Patch38.fixed_ratios (represented ha ma) (represented hb mb) c
  intro i
  have e := k i
  rwa [fixed38,pair_read (Patch38.fixed_setting _),pair_read (Patch38.fixed_setting _),
    ←Complex.ofReal_mul,Complex.ofReal_inj] at e

assert_kernel_only pair_positive
assert_kernel_only pair_read
assert_kernel_only positive38
assert_kernel_only fixed_complete38
assert_kernel_only fixed_scale38
end
end TetraStereo.Clar.Physical

import TetraStereo.Combinatorics.UniversalMolClarPhysicalBudget
import TetraStereo.Combinatorics.UniversalMolClarPhysicalEdge

/-! # The signed contrast of any setting with two X sites

For two states agreeing through one X use, the discrepancy of
a fixed full outcome reverses sign when either X label is changed.
The other sites, including all spectator outcomes, are fixed.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product Function
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem binary_extensions (z : Bits I) (i : Sites I) :
    extensions (univ.erase i) z = {update z i false,update z i true} := by
  ext y
  simp only [extensions,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,mem_erase,and_true]
  constructor
  · intro h
    have e : y = update z i (y i) := by
      funext k
      by_cases p : k = i
      · rw [p,update_self]
      rw [update_of_ne p,h k p]
    cases u : y i
    · exact Or.inl (by rwa [u] at e)
    · exact Or.inr (by rwa [u] at e)
  · rintro (rfl|rfl) j m <;> rw [update_of_ne m]

theorem omit_axis (a z : Bits I) (i : Sites I) :
    marginal (univ.erase i) a z = marginal (univ.erase i) (update a i false) z := by
  unfold marginal
  congr 1
  funext j
  by_cases e : j = i
  · simp [e]
  rw [update_of_ne e]

theorem omit_sum {r : ℕ} (A : Ens (Bits I) r) (a z : Bits I) (i : Sites I) :
    read A (marginal (univ.erase i) a z) =
      read A (effect (setting a (update z i false))) + read A (effect (setting a (update z i true))) := by
  have ne : update z i false ≠ update z i true := by
    intro h
    have e := congrFun h i
    simp at e
  rw [marginal_sum,binary_extensions,sum_pair ne]

theorem drop_axis {a : Bits I} {i : Sites I} (u : a i = true) :
    flips (update a i false) = flips a - 1 := by
  have p : (univ.filter fun j => update a i false j = true) =
      (univ.filter fun j => a j = true).erase i := by
    ext k
    by_cases e : k = i <;> simp [e]
  rw [flips,p,card_erase_of_mem (show i ∈ (univ.filter fun j => a j = true) from mem_filter.mpr ⟨mem_univ _,u⟩)]
  rfl

variable {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def gap (A : Ens (Bits I) r) (B : Ens (Bits I) s) (a z : Bits I) :=
  read A (effect (setting a z)) - read B (effect (setting a z))

theorem toggle {n : ℕ} (h : Through n A B) {a : Bits I} (f : flips a ≤ n+1) (z : Bits I)
    {i : Sites I} (u : a i = true) :
    gap A B a (update z i false) = -gap A B a (update z i true) := by
  have k : read A (marginal (univ.erase i) a z) = read B (marginal (univ.erase i) a z) := by
    rw [omit_axis,marginal_sum,marginal_sum]
    exact sum_congr rfl fun y _ => h _ (by rw [drop_axis u];omega) y
  rw [omit_sum,omit_sum] at k
  unfold gap
  linear_combination k

assert_kernel_only toggle
end
end TetraStereo.Clar.Physical

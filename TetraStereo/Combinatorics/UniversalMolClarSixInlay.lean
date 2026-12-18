import TetraStereo.Combinatorics.UniversalMolClarSixQuad

/-! # Extending a pair of matchings by disjoint dimers

An inlay records the two reindexings, one for each color class.
The remaining spins can support their own matching. The physical
singlet product then factors without a gauge or permutation sign.
-/
namespace TetraStereo.Clar.Six
open Equiv Quantum
open scoped Classical
noncomputable section

structure Inlay (I J K : Type*) where
  left : I ⊕ J ≃ K
  right : I ⊕ J ≃ K

namespace Inlay
variable {I J K : Type*} (e : Inlay I J K) {r : ℕ}

def sites : Sites I ⊕ Sites J ≃ Sites K :=
  (sumSumSumComm I I J J).trans (sumCongr e.left e.right)

def parts {W : Type*} : (Sites K → W) ≃ (Sites I → W) × (Sites J → W) :=
  (arrowCongr e.sites.symm (Equiv.refl W)).trans (sumArrowEquivProdArrow _ _ _)

def splice (p : Perm I) (q : Perm J) : Perm K :=
  e.right.symm.trans ((sumCongr p q).trans e.left)

def extend (D : Quad I) (q : Perm J) : Quad K :=
  ⟨e.splice D.p q,e.splice D.q q,e.splice D.r q,e.splice D.s q⟩

theorem extend_swap (D : Quad I) (q : Perm J) :
    e.extend D.swap q = (e.extend D q).swap := rfl

theorem splice_left (p : Perm I) (q : Perm J) (i : I) :
    e.splice p q (e.right (.inl i)) = e.left (.inl (p i)) := by simp [splice]

theorem splice_right (p : Perm I) (q : Perm J) (j : J) :
    e.splice p q (e.right (.inr j)) = e.left (.inr (q j)) := by simp [splice]

variable [Fintype I] [Fintype J] [Fintype K]

theorem splice_bond (p : Perm I) (q : Perm J) (x : Bits K) :
    Bonds.bond (e.splice p q) x = Bonds.bond p (e.parts x).1 * Bonds.bond q (e.parts x).2 := by
  rw [Bonds.bond,tailKet,power,tens,←Equiv.prod_comp e.right,Fintype.prod_sum_type]
  have g (i : K) : Bonds.groups (e.splice p q) x i =
      Dimer.spin (x (.inl (e.splice p q i))) (x (.inr i)) := rfl
  simp only [g,splice_left,splice_right]
  rfl

def attach (A : Ens (Bits I) r) (q : Perm J) : Ens (Bits K) r :=
  fun x j => A (e.parts x).1 j * Bonds.bond q (e.parts x).2

theorem extend_linked (D : Quad I) (q : Perm J) :
    (e.extend D q).linked = e.attach D.linked q := by
  funext x j
  fin_cases j <;> simp [extend,Quad.linked,attach,splice_bond] <;> ring

theorem overlap_of_extension {D : Quad I} {q : Perm J} (h : (e.extend D q).Overlap) :
    D.Overlap := by
  intro x
  have a := Star.bond_ne (Star.anchor_fits q)
  have f := h (e.parts.symm (x,Star.anchor J))
  simp only [extend,splice_bond,Equiv.apply_symm_apply] at f
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Bonds.bond D.r x) (Bonds.bond q _)] at f
  exact mul_right_cancel₀ (mul_ne_zero a a) f

assert_kernel_only splice_bond
assert_kernel_only extend_linked
assert_kernel_only overlap_of_extension
end Inlay
end
end TetraStereo.Clar.Six

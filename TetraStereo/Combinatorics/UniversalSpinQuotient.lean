import TetraStereo.Combinatorics.UniversalSpinIntegral
import TetraStereo.Combinatorics.UniversalSpinBlocks
import TetraStereo.Combinatorics.UniversalSpinJoint

/-!
# The lattice quotient is a permutation trace

The data used below are *orders of actual quotients*. No cardinality or
identification with a parity code is an assumption. The equivalence
also allows arbitrary restrictions on the physical marked coordinates.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Lattice.Blocks
open Equiv Module LinearMap

variable {I P X Y : Type} [Fintype I] [Fintype P] [Fintype X] [Fintype Y]
    (B : Blocks I P X Y) (g : Perm I)

def cover : Cover (B.edges g) := ⟨B.left_total g,B.right_total g⟩

def strings : Classes (B.edges g) ≃ Payload P g := by
  letI : Nonempty X := ⟨B.leftPoint⟩
  letI : Nonempty Y := ⟨B.rightPoint⟩
  exact (B.cover g).quotientIso.toEquiv.trans (B.codeEquiv g)

def physical (q : Classes (B.edges g)) : I → Bool := ((B.strings g q).1).val

/-- Interpret the original bits directly on an integer representative. -/
theorem physical_mk (z : sat (row (B.edges g))) (i : I) :
    B.physical g (QuotientAddGroup.mk z) i =
    bit.symm (((B.cover g).num z.val (.inl (B.markL (.inl (.inl i))))) : ZMod 2) :=
  rfl

theorem order :
    Nat.card (Classes (B.edges g)) = 2 ^ cycles g * 2 ^ Fintype.card P := by
  rw [Nat.card_congr (B.strings g), Nat.card_prod, Nat.card_congr (cycleEquiv (D := Bool) g),
    Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Nat.card_eq_fintype_card (α := P), Fintype.card_bool]
  rfl

def refinedEquiv (test : (I → Bool) → Prop) :
    {q : Classes (B.edges g) // test (B.physical g q)} ≃ Seam.fixed g test × (P → Bool) where
  toFun q := (⟨(B.strings g q.val).1.val,(B.strings g q.val).1.property,q.property⟩,
    (B.strings g q.val).2)
  invFun w := by
    let x : Payload P g := (⟨w.1.val,w.1.property.1⟩,w.2)
    refine ⟨(B.strings g).symm x,?_⟩
    rw [physical, Equiv.apply_symm_apply]
    exact w.1.property.2
  left_inv q := by
    apply Subtype.ext
    exact (B.strings g).symm_apply_apply q.val
  right_inv w := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [Equiv.apply_symm_apply]
    · simp only [Equiv.apply_symm_apply]

theorem refined_order (test : (I → Bool) → Prop) :
    Nat.card {q : Classes (B.edges g) // test (B.physical g q)} =
      Nat.card (Seam.fixed g test) * 2 ^ Fintype.card P := by
  rw [Nat.card_congr (B.refinedEquiv g test),Nat.card_prod,Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool),Nat.card_eq_fintype_card (α := P),Fintype.card_bool]

/-- Remove the free padding factor once for each word. -/
def count : ℂ := (Nat.card (Classes (B.edges g)) : ℂ) / (2 : ℂ) ^ Fintype.card P

theorem count_eq : B.count g = (2 : ℂ) ^ cycles g := by
  rw [count,B.order]
  push_cast
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (b : Basis (I → Bool) ℂ V) (ρ : Perm I →* Module.End ℂ V)
  (act : ∀ p x, ρ p (b x) = b (x ∘ (p⁻¹ : Perm I)))

include b act in
theorem trace : B.count g = LinearMap.trace ℂ V (ρ g) := by
  rw [count_eq,site_trace b g (ρ g) (act g),Fintype.card_bool,Nat.cast_ofNat]

assert_kernel_only strings
assert_kernel_only physical_mk
assert_kernel_only order
assert_kernel_only refined_order
assert_kernel_only trace

end TetraStereo.Combinatorics.SpinReturn.Lattice.Blocks

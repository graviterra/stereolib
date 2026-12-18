import TetraStereo.Combinatorics.UniversalMolClarXYZContinuity

/-! # Restricting a finite outcome table to one side of a bit test -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {x : Sites I} {i j : I}

def flipAt (x : Sites I) : Equiv.Perm (Bits I) where
  toFun z := turn z x
  invFun z := turn z x
  left_inv z := by simp [turn]
  right_inv z := by simp [turn]
def flipBoth (i j : I) : Equiv.Perm (Bits I) := (flipAt (.inl j)).trans (flipAt (.inr i))

variable [Fintype I] {p : Bits I → Prop} {f g h : Bits I → ℂ}
def mass (f : Bits I → ℂ) : ℝ := ∑ z, ‖f z‖
def part (p : Bits I → Prop) (f : Bits I → ℂ) : ℝ := ∑ z, if p z then ‖f z‖ else 0

theorem positive (f : Bits I → ℂ) : 0 ≤ mass f := sum_nonneg fun _ _ => norm_nonneg _

theorem parts (p : Bits I → Prop) (f : Bits I → ℂ) :
    part p f + part (fun z => ¬p z) f = mass f := by
  rw [part,part,←sum_add_distrib,mass]
  exact sum_congr rfl fun z _ => by by_cases e : p z <;> simp [e]

theorem part_le (p : Bits I → Prop) (f : Bits I → ℂ) : part p f ≤ mass f :=
  sum_le_sum fun z _ => by split <;> simp

theorem part_add (p : Bits I → Prop) (e : ∀ z, f z + g z = h z) :
    part p f ≤ part p h + part p g := by
  rw [part,part,part,←sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  split
  · have l := norm_sub_le (h z) (g z)
    rwa [←e,add_sub_cancel_right,e] at l
  simp

theorem part_change (e : Equiv.Perm (Bits I)) {q : Bits I → Prop}
    (c : ∀ z, p z ↔ q (e z)) (k : ∀ z, ‖f z‖ = ‖g (e z)‖) :
    part p f = part q g := by
  apply Fintype.sum_equiv e
  intro z
  simp [c z,k z]

theorem mass_change (e : Equiv.Perm (Bits I)) (k : ∀ z, ‖f z‖ = ‖g (e z)‖) :
    mass f = mass g := Fintype.sum_equiv e _ _ k

assert_kernel_only parts
assert_kernel_only part_change
end
end TetraStereo.Clar.XYZ

import TetraStereo.Combinatorics.UniversalMolClarXYZSymmetric

/-! # The equal-bit half of the spectator test -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}
def alike (a u : I) (z : Bits I) := z (.inl a) = z (.inr u)

theorem Top.separate (k : Top c S v u a b) (g : Covered c S) (A : Pair E → ℂ) :
    part (alike a u) (double c S A v b) ≤ part (alike a u) (total c S A) ∧
    part (alike a u) (bothSum c S A v b) ≤ part (alike a u) (total c S A) := by
  have ne : u ≠ v := by
    intro e
    have h := k.west
    rw [e] at h
    simp [Hex.west,Hex.north] at h
    have := congrArg Prod.fst h; simp at this; omega
  have r (z : Bits I) : alike a u z ↔ alike a u (flipBoth v b z) := by
    change _ ↔ alike a u (toggle z v b)
    simp [alike,toggle,turn,ne,k.ne]
  have p (z : Bits I) (e : alike a u z) :
      total c S A (flipBoth v b z) = double c S A v b z - bothSum c S A v b z := by
    change total c S A (toggle z v b) = _
    rw [←pieces k.toRim g]
    unfold bothSum double single
    rw [(k.reverse g e false).eq A,(k.reverse g e true).eq A,(k.steady z).eq A]
    ring
  have t (z : Bits I) (e : alike a u z) :
      ‖total c S A z‖ + ‖total c S A (flipBoth v b z)‖ =
      ‖double c S A v b z + bothSum c S A v b z‖ + ‖double c S A v b z - bothSum c S A v b z‖ := by
    rw [p z e,add_comm (double _ _ _ _ _ _),pieces k.toRim g]
  constructor
  · exact part_half _ r fun z e => by rw [t z e];exact two_sides.1
  exact part_half _ r fun z e => by rw [t z e];exact two_sides.2

theorem singles_mass (e : Equiv.Perm (Bits I)) (w : ∀ z, ∃ q ≠ 0, Oppose c S v b (e z) z q)
    (A : Pair E → ℂ) (s : Bool) :
    mass (single c S A v b s) ≤ mass (bothSum c S A v b) := by
  have t := project_each (f := single c S A v b false) (g := single c S A v b true)
      (h := bothSum c S A v b) e (fun _ => rfl)
      (fun z => by obtain ⟨q,n,o⟩ := w z;exact o.difference n A)
  cases s;exact t.1;exact t.2

assert_kernel_only Top.separate
assert_kernel_only singles_mass
end
end TetraStereo.Clar.XYZ

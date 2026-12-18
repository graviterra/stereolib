import TetraStereo.Combinatorics.UniversalMolClarXYZPermute

/-! # Every branch of a covered split costs at most a factor of two in total mass -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}
theorem transport_mass {f g h : Bits I → ℂ} (p : Bits I → Prop) (e : ∀ z, f z + g z = h z)
    (l : part p f ≤ part p h) (r : part p g ≤ part p h)
    (d : part (fun z => ¬p z) f = part p f) :
    mass f ≤ 2 * mass h ∧ mass g ≤ 2 * mass h := by
  have b := part_add (fun z => ¬p z) (f := g) (g := f) (h := h)
    (fun z => by rw [add_comm,e])
  constructor <;> linarith only [parts p f,parts p g,parts p h,part_le p h,l,r,d,b]

theorem Top.mass_bound (k : Top c S v u a b) (g : Covered c S) (A : Pair E → ℂ) :
    mass (double c S A v b) ≤ 2 * mass (total c S A) ∧
      ∀ s, mass (single c S A v b s) ≤ 2 * mass (total c S A) := by
  obtain ⟨x,y⟩ := k.separate g A
  obtain ⟨w,h⟩|⟨t,h⟩ := k.toRim.alternative g
  · have d : part (fun z => ¬alike a u z) (double c S A v b) =
        part (alike a u) (double c S A v b) := by
      refine part_change (flipAt (.inl a)) (fun z => ?_) (fun z => ?_)
      · change ¬alike a u z ↔ alike a u (turn z (.inl a))
        simp [alike,turn];exact (show ∀ x y : Bool, (¬x = y) ↔ x = !y by decide) _ _
      exact ((h.full k.toRim z).norm_eq one_ne_zero A).symm
    obtain ⟨l,r⟩ := transport_mass _ (fun z => by rw [add_comm,pieces k.toRim g]) x y d
    exact ⟨l,fun s => (singles_mass (flipAt (.inl a)) (h.opposite k.toRim g) A s).trans r⟩
  have d : part (fun z => ¬alike a u z) (bothSum c S A v b) =
      part (alike a u) (bothSum c S A v b) := by
    rw [←k.equal_cost g h A]
    refine part_change (flipBoth t a) (fun z => ?_) (fun z => ?_)
    · have ne : u ≠ t := by
        intro eq
        have s := k.west.symm.trans ((congrArg _ eq).trans h.pos)
        simp [Hex.west,north,south] at s
      change ¬alike a u z ↔ alike a u (toggle z t a)
      simp [alike,toggle,turn,ne];exact (show ∀ x y : Bool, (¬x = y) ↔ x = !y by decide) _ _
    obtain ⟨q,n,o⟩ := h.exchange k.toRim g z
    exact (o.back n).difference (inv_ne_zero n) A
  obtain ⟨l,r⟩ := transport_mass _ (pieces k.toRim g A) y x d
  exact ⟨r,fun s => (singles_mass (flipBoth t a) (h.exchange k.toRim g) A s).trans l⟩

assert_kernel_only Top.mass_bound
end
end TetraStereo.Clar.XYZ

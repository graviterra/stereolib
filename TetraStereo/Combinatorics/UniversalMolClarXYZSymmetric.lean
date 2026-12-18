import TetraStereo.Combinatorics.UniversalMolClarXYZMass

/-! # Averaging a sum with its reflection costs no mass -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {f g h : Bits I → ℂ}

theorem two_sides {p q : ℂ} :
    2 * ‖p‖ ≤ ‖p+q‖ + ‖p-q‖ ∧ 2 * ‖q‖ ≤ ‖p+q‖ + ‖p-q‖ := by
  exact ⟨by simpa only [show p+q+(p-q) = 2*p by ring,norm_mul,Complex.norm_ofNat] using
    norm_add_le (p+q) (p-q),by
    simpa only [show p+q-(p-q) = 2*q by ring,norm_mul,Complex.norm_ofNat] using
      norm_sub_le (p+q) (p-q)⟩

theorem part_half {p : Bits I → Prop} (e : Equiv.Perm (Bits I)) (c : ∀ z, p z ↔ p (e z))
    (k : ∀ z, p z → 2 * ‖f z‖ ≤ ‖g z‖ + ‖g (e z)‖) :
    part p f ≤ part p g := by
  have m : part p g = part p (fun z => g (e z)) :=
    Eq.symm (part_change e c (fun _ => rfl))
  have d : 2 * part p f ≤ part p g + part p (fun z => g (e z)) := by
    unfold part
    rw [mul_sum,←sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    by_cases t : p z
    · simp only [t,if_true];exact k z t
    simp [t]
  rw [←m] at d
  linarith

theorem project_each (e : Equiv.Perm (Bits I)) (a : ∀ z, ‖h z‖ = ‖f z+g z‖)
    (d : ∀ z, ‖h (e z)‖ = ‖f z-g z‖) : mass f ≤ mass h ∧ mass g ≤ mass h := by
  have w : mass h = mass (fun z => h (e z)) :=
    Eq.symm (mass_change e (fun _ => rfl))
  have k (l : Bits I → ℂ) (j : ∀ z, 2 * ‖l z‖ ≤ ‖f z+g z‖ + ‖f z-g z‖) :
      mass l ≤ mass h := by
    have r : 2 * mass l ≤ mass h + mass (fun z => h (e z)) := by
      unfold mass
      rw [mul_sum,←sum_add_distrib]
      exact sum_le_sum fun z _ => by rw [a z,d z];exact j z
    rw [←w] at r
    linarith
  exact ⟨k f fun _ => two_sides.1,k g fun _ => two_sides.2⟩

assert_kernel_only part_half
assert_kernel_only project_each
end
end TetraStereo.Clar.XYZ

import TetraStereo.Combinatorics.UniversalMolClarSixCorrection

/-! # Interpolation on the hidden sections

If precisely k readings suffice to complement a known data set
and the latter misses a k-dimensional physical section, arbitrary
changes of the k readings can be matched by signed displacements
in that section.
-/
namespace TetraStereo.Clar.Patch50.Cell
open Six Quantum Inertia
open scoped Classical
noncomputable section

variable {U : Type*} [Fintype U] {given : Instance → Prop} {L : (U → ℝ) →ₗ[ℝ] Param}
  {r s k : ℕ}

theorem restriction_onto (inj : Function.Injective L) (keep : Preserves given L)
    (count : Fintype.card U = k) {f : Fin k → Reading} (ok : Resolves given f)
    (y : Fin k → ℝ) : ∃ x, ∀ i, f i (perturb (L x)) = y i := by
  have eq : Module.finrank ℝ (U → ℝ) = Module.finrank ℝ (Fin k → ℝ) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,count]
  obtain ⟨x,h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp
    (restriction_inj inj keep ok) y
  exact ⟨x,congrFun h⟩

theorem interpolate (inj : Function.Injective L) (keep : Preserves given L)
    (count : Fintype.card U = k) (w : Fin k → Word50)
    (ok : Resolves given (fun i => probe (matrix (w i))))
    (A : Ens Space r) (B : Ens Space s) :
    ∃ x : U → ℝ, ∀ i, read A (matrix (w i)) - read B (matrix (w i)) = slope (L x) (w i) := by
  obtain ⟨x,hit⟩ := restriction_onto inj keep count ok
    (fun i => probe (matrix (w i)) (gram A) - probe (matrix (w i)) (gram B))
  refine ⟨x,fun i => ?_⟩
  rw [←perturb_probe,←apply_probe,←apply_probe,←Complex.ofReal_sub,hit i]

assert_kernel_only restriction_onto
assert_kernel_only interpolate
end
end TetraStereo.Clar.Patch50.Cell

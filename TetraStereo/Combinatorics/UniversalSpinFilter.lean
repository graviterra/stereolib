import TetraStereo.KernelOnly
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# A finite trace test for the symmetry of an energy level

Strip the whole root from the characteristic polynomial before evaluation.
Twisted traces then recover the character on the entire energy space,
including every copy at a tie.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn
open Polynomial Module Module.End LinearMap
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (H : Module.End ℂ V) (E : ℂ)

def strip : ℂ[X] := H.charpoly /ₘ (X - C E) ^ (H.charpoly.rootMultiplicity E)

theorem strip_at : (strip H E).eval E ≠ 0 :=
  eval_divByMonic_pow_rootMultiplicity_ne_zero E H.charpoly_monic.ne_zero

theorem strip_off {μ : ℂ} {x : V} (hx : H.HasEigenvector μ x) (h : μ ≠ E) :
    (strip H E).eval μ = 0 := by
  have hr : H.charpoly.eval μ = 0 := by
    refine Or.resolve_right (smul_eq_zero.1 ?_) hx.2
    rw [← aeval_apply_of_hasEigenvector hx, H.aeval_self_charpoly, zero_apply]
  have hc := congrArg (fun p : ℂ[X] => p.eval μ) (H.charpoly.pow_mul_divByMonic_rootMultiplicity_eq E)
  change (((X - C E) ^ H.charpoly.rootMultiplicity E) * strip H E).eval μ = H.charpoly.eval μ at hc
  rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, hr] at hc
  exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr h))

def projector : Module.End ℂ V := ((strip H E).eval E)⁻¹ • aeval H (strip H E)

theorem projector_on {x : V} (hx : x ∈ eigenspace H E) : projector H E x = x := by
  by_cases h : x = 0
  · simp [h]
  have ev : H.HasEigenvector E x := ⟨hx,h⟩
  rw [projector, smul_apply, aeval_apply_of_hasEigenvector ev, inv_smul_smul₀ (strip_at H E)]

theorem projector_into (h : H.IsSymmetric) (x : V) : projector H E x ∈ eigenspace H E := by
  let B := h.eigenvectorBasis rfl
  rw [mem_eigenspace_iff]
  have eq : H.comp (projector H E) = E • projector H E := by
    apply B.toBasis.ext
    intro i
    change H (projector H E (B i)) = E • projector H E (B i)
    have ev := h.hasEigenvector_eigenvectorBasis rfl i
    by_cases he : (h.eigenvalues rfl i : ℂ) = E
    · have hv : B i ∈ eigenspace H E := by
        exact mem_eigenspace_iff.mpr ((mem_eigenspace_iff.mp ev.1).trans
          (congrArg (fun u : ℂ => u • B i) he))
      rw [projector_on H E hv, mem_eigenspace_iff.mp hv]
    · have hz : projector H E (B i) = 0 := by
        rw [projector, smul_apply, aeval_apply_of_hasEigenvector ev, strip_off H E ev he,
          zero_smul, smul_zero]
      rw [hz, map_zero, smul_zero]
  exact LinearMap.congr_fun eq x

/-- Without eigenvectors, using at most dim V − m + 1 twisted moments,
where m is the multiplicity of E. No other roots are inputs. -/
def reading (U : Module.End ℂ V) : ℂ :=
  ((strip H E).eval E)⁻¹ *
    ∑ i ∈ Finset.range ((strip H E).natDegree + 1),
      (strip H E).coeff i * trace ℂ V (U * H ^ i)

theorem degree : (strip H E).natDegree = finrank ℂ V - H.charpoly.rootMultiplicity E := by
  rw [strip, natDegree_divByMonic _ ((monic_X_sub_C E).pow _), natDegree_pow,
    natDegree_X_sub_C, mul_one, H.charpoly_natDegree]

theorem reading_trace (U : Module.End ℂ V) :
    reading H E U = trace ℂ V (U * projector H E) := by
  rw [projector, aeval_eq_sum_range, mul_smul_comm, map_smul, Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, smul_eq_mul, reading]

omit [FiniteDimensional ℂ V] in
theorem preserves (U : Module.End ℂ V) (hu : Commute H U) :
    ∀ x ∈ eigenspace H E, U x ∈ eigenspace H E := by
  intro x hx
  rw [mem_eigenspace_iff] at hx ⊢
  change (H * U) x = _
  rw [hu.eq, Module.End.mul_apply, hx, map_smul]

theorem reading_restrict (h : H.IsSymmetric) (U : Module.End ℂ V) (hu : Commute H U) :
    reading H E U = trace ℂ (eigenspace H E) (U.restrict (preserves H E U hu)) := by
  let f := (projector H E).codRestrict (eigenspace H E) (projector_into H E h)
  let g := U.comp (eigenspace H E).subtype
  have fg : f.comp g = U.restrict (preserves H E U hu) := by
    ext x
    exact projector_on H E (preserves H E U hu x x.property)
  rw [reading_trace, ← fg]
  exact trace_comp_comm' f g

theorem commutes (U : Module.End ℂ V) (hu : Commute H U) : Commute (projector H E) U := by
  rw [projector, aeval_eq_sum_range]
  apply Commute.smul_left
  apply Commute.sum_left
  intro i _
  exact (hu.pow_left i).smul_left _

theorem range_eq (h : H.IsSymmetric) :
    LinearMap.range (projector H E) = eigenspace H E := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact projector_into H E h x
  · exact fun x hx => ⟨x,projector_on H E hx⟩

assert_kernel_only reading_restrict
assert_kernel_only degree
assert_kernel_only range_eq

end TetraStereo.Combinatorics.SpinReturn

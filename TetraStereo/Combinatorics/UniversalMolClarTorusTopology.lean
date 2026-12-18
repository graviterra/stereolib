import TetraStereo.Combinatorics.UniversalMolClarTorusParameters

/-! # The pure physical fiber is homeomorphic to a torus

The topology is the usual Euclidean subspace topology on rank-one
density matrices. The phase map is continuous and bijective from a
compact product of ordinary unit circles to this Hausdorff subspace.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_apply)
variable {h : ℕ} {w : Label h → ℂ}

theorem phase_sphere : {z : ℂ | Complex.normSq z = 1} = Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp only [Set.mem_setOf_eq,Metric.mem_sphere,dist_zero_right,← Complex.sq_norm]
  constructor
  · intro e
    nlinarith [norm_nonneg z]
  · intro e
    rw [e,one_pow]

theorem phase_compact : CompactSpace Phase := by
  apply (isCompact_iff_compactSpace (s := {z : ℂ | Complex.normSq z = 1})).mp
  rw [phase_sphere]
  exact isCompact_sphere _ _

theorem phased_continuous (w : Label h → ℂ) (s : Label h) :
    Continuous (fun u : Parameters h => phased w u s) := by
  by_cases t : s = origin h
  · simp only [t,phased_origin]
    exact continuous_const
  simp only [phased,dif_neg t]
  have k : Continuous (fun u : Parameters h => u ⟨s,t⟩) := continuous_apply _
  exact (continuous_subtype_val.comp k).mul continuous_const

theorem amplitudes_continuous (w : Label h → ℂ) (x : State h) :
    Continuous (fun u : Parameters h => superpose (phased w u) x) := by
  simp only [superpose_apply]
  exact continuous_finset_sum _ fun s _ => (phased_continuous w s).mul continuous_const

theorem parametrize_continuous (w : Label h → ℂ) : Continuous (parametrize w) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro x y
  simp only [density_apply,Inertia.gram,Fintype.sum_unique,vector]
  exact (amplitudes_continuous w y).star.mul (amplitudes_continuous w x)

def torus (n : ∀ s, w s ≠ 0) : Parameters h ≃ₜ pureSet w := by
  letI : CompactSpace Phase := phase_compact
  exact Continuous.homeoOfEquivCompactToT2 (f := phaseEquiv n) (parametrize_continuous w)

def uniformTorus (h : ℕ) : Parameters h ≃ₜ pureSet (flat h) := torus flat_ne

theorem uniform_fiber (h : ℕ) :
    Nonempty (Parameters h ≃ₜ pureSet (flat h)) ∧ Fintype.card (Free h) = 2^h - 1 :=
  ⟨⟨uniformTorus h⟩,free_count h⟩

assert_kernel_only phase_sphere
assert_kernel_only parametrize_continuous
assert_kernel_only torus
assert_kernel_only uniform_fiber
end
end TetraStereo.Clar.Torus

import TetraStereo.Combinatorics.UniversalMolClarSixPureOne
import TetraStereo.Combinatorics.UniversalMolClarSupportWitness

/-! # Real rays and unrestricted competitors

For a real ray the same probe suffices. Without a singlet
promise it is enough to add the single zero-probability
test for nonzero magnetization in the common X setting.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Quantum Inertia Support
open scoped Classical
noncomputable section

variable {r : ℕ} {A : Ens (Bits Idx) r} {f : Bits Idx → ℂ}

theorem ray (u : RealRay f) (t : Drawn G.edge (vector f))
    (h : Drawn G.edge A) (z : SameZ (vector f) A)
    (w : read (vector f) (matrix probe) = read A (matrix probe)) : gram (vector f) = gram A := by
  obtain ⟨c,s,v⟩ := u
  have d : Drawn G.edge (vector (c • f)) := by
    rw [drawn_iff,inSpan_vector] at t ⊢
    exact Submodule.smul_mem _ _ t
  rw [←phase_gram f s]
  refine one_moment v d h (fun x => by rw [phase_gram f s,z]) ?_
  rw [Quantum.read,phase_gram f s]
  exact w

theorem ray_singlet (u : RealRay f) (t : Drawn G.edge (vector f))
    (h : TotalSinglet A) (z : SameZ (vector f) A)
    (w : read (vector f) (matrix probe) = read A (matrix probe)) : gram (vector f) = gram A :=
  ray u t (t.confine Patch50.chart h z) z w

theorem ray_zero (u : RealRay f) (t : Drawn G.edge (vector f))
    (z : SameZ (vector f) A) (x : imbalance A = 0)
    (w : read (vector f) (matrix probe) = read A (matrix probe)) : gram (vector f) = gram A :=
  ray u t (drawn_iff.mpr ((common_iff (chart_two Patch50.chart)).mpr
    ⟨(drawn_iff.mp t).words.transport z,leak_zero.mp x⟩)) z w

assert_kernel_only ray
assert_kernel_only ray_singlet
assert_kernel_only ray_zero
end
end TetraStereo.Clar.Patch50.Rigidity

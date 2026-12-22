import TetraStereo.Gaussian.PrimaryRelation
import TetraStereo.Gaussian.PrimaryObservation

/-!
# Graviterra — simultaneous upper certificate for an old h-wire relation

Use an exhaustion for the given action, and independent-list geometry
for the generic comparison. On both sides rank-nullity is used also on
the restriction to the kernel of the visible output. This produces the
witness inequalities of the measured optimization problem.
-/

noncomputable section
namespace Graviterra.Primary.Wire
open LinearMap Chain
variable {K P V ι : Type*} [Field K] [AddCommGroup P] [Module K P]
  [AddCommGroup V] [Module K V] {h a : ℕ} {A B : Module.End K P}
  {M : Relation K P V h} {D : Law ι} {f : ι → Sample K} {r : Submodule K V → ℝ}

structure Comparison (A B : Module.End K P) (M : Relation K P V h) (D : Law ι)
    (f : ι → Sample K) (a : ℕ) (r : Submodule K V → ℝ) where
  R : Ranks (answer K P V h) (question K P V h)
  G : Submodule K (Bundle h P V)
  T : Module.End K (Bundle h P V)
  U : Module.End K (Bundle h P V)
  left : extendsInput A T
  right : extendsInput B U
  obs : Observation R M G (visible K P V h) T D f a h
  normalization : obs.r (run M A) = r (run M A)
  full : Residual R M ⊤ U 1
  cut : Residual R (small M (visible K P V h)) ⊤ U 1
  nullity : let Y := roots (answer K P V h) (question K P V h) U M
            R.r Y = R.r (Y ⊓ ker (visible K P V h)) + r (Y.map (visible K P V h))

namespace Comparison
variable (C : Comparison A B M D f a r)

theorem generic_rank : r (run M B) = C.R.genericRead (small M (visible K P V h)) M := by
  have s := C.full.kernel_rank
  have t := C.cut.kernel_rank
  simp only [inf_top_eq,one_mul] at s t
  have v := C.nullity
  dsimp only at v
  have e : roots (answer K P V h) (question K P V h) C.U M ⊓ ker (visible K P V h) =
      roots (answer K P V h) (question K P V h) C.U (small M (visible K P V h)) := by
    rw [roots,roots,small,inf_right_comm]
  rw [e,s,t] at v
  rw [as_comparison M C.right,Ranks.genericRead]
  linarith only [v]

theorem actual_rank : r (run M A) =
    D.mean (r (run M B)) (C.R.profile f (small M (visible K P V h)) M) := by
  rw [C.generic_rank,← C.obs.value_eq,Observation.value,← C.normalization,as_comparison M C.left]

include C in
theorem witness [Infinite K]
    (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p) :
    ∃ (profile : ι → ℕ → ℝ) (cost : ι → ℝ),
      r (run M A) = D.mean (r (run M B)) profile ∧
      (∀ i, 0 ≤ cost i) ∧ (∀ s : Finset ι, ∑ i ∈ s, cost i ≤ h) ∧
      ∀ i k, |profile i k - r (run M B)| ≤ clipped a (deg f i) k (cost i) := by
  let read := C.obs.read
  refine ⟨_,C.R.cost f (small M (visible K P V h)) M,C.actual_rank,
    C.R.cost_nonneg f pair read.inside read.ok inf_le_left,
    fun s => (C.R.shared_budget f pair read.inside read.ok inf_le_left s).trans C.obs.cost,?_⟩
  rw [C.generic_rank]
  exact read.clip f pair

end Comparison
end Graviterra.Primary.Wire

#print axioms Graviterra.Primary.Wire.Comparison.generic_rank
#print axioms Graviterra.Primary.Wire.Comparison.actual_rank
#print axioms Graviterra.Primary.Wire.Comparison.witness

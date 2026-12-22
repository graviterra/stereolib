import TetraStereo.Gaussian.PrimarySpecialize

/-!
# Graviterra — actual readout ranks and their generic discrepancy budget

Restriction to the kernel of a fixed output map gives the smaller domain.
The projection rank is its difference of companion nullities by
rank-nullity. The generic projection is the cofinite limit of the
degree-one readouts. This gives both the arity cap and the single
weighted budget for the same quantities.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open Polynomial LinearMap Finset Filter Topology

variable {K V W E ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup E] [Module K E]
  {A J : V →ₗ[K] W} {Z : Submodule K V} {H : V →ₗ[K] E}

def small (Z : Submodule K V) (H : V →ₗ[K] E) := Z ⊓ ker H

theorem read_kernel (A J : V →ₗ[K] W) (Z : Submodule K V) (H : V →ₗ[K] E)
    (a : Sample K) :
    part A J Z a.p a.n ⊓ ker (diag H a.n) = part A J (small Z H) a.p a.n := by
  ext x
  have d : x ∈ ker (diag H a.n) ↔ ∀ i, H (x i) = 0 :=
    ⟨fun h i => congrFun (LinearMap.mem_ker.mp h) i,
      fun h => LinearMap.mem_ker.mpr (funext h)⟩
  simp only [part,small,Submodule.mem_inf,d,mem_box]
  simp_rw [LinearMap.mem_ker]
  grind

structure Readout (R : Ranks A J) (Z : Submodule K V) (H : V →ₗ[K] E) (a : ℕ) where
  ok : R.good Z
  inside : R.good (small Z H)
  r : ∀ n, Submodule K (Vec n E) → ℝ
  nonneg : ∀ n L, 0 ≤ r n L
  bound : ∀ n L, r n L ≤ ((n:ℝ)+1)*a
  nullity : ∀ b : Sample K,
    let T := part A J Z b.p b.n
    R.inputs b.n T = R.inputs b.n (T ⊓ ker (diag H b.n)) +
      r b.n (T.map (diag H b.n))

namespace Readout
variable {R : Ranks A J} {a : ℕ} (D : Readout R Z H a)

def value (b : Sample K) := D.r b.n ((part A J Z b.p b.n).map (diag H b.n))

theorem value_eq (b : Sample K) :
    D.value b = R.projected (small Z H) Z b := by
  have h := D.nullity b
  dsimp only at h
  rw [read_kernel A J Z H b] at h
  unfold value Ranks.projected
  linarith

theorem limit :
    Tendsto (fun x : K => D.value (linear x)) cofinite (𝓝 (R.genericRead (small Z H) Z)) := by
  simp_rw [D.value_eq]
  exact (R.linear_limit D.ok).sub (R.linear_limit D.inside)

include D
theorem generic_bounds [Infinite K] :
    0 ≤ R.genericRead (small Z H) Z ∧ R.genericRead (small Z H) Z ≤ a := by
  refine ⟨ge_of_tendsto D.limit (Eventually.of_forall (fun _ => D.nonneg _ _)),
    le_of_tendsto D.limit (Eventually.of_forall ?_)⟩
  intro x
  simpa only [Nat.cast_zero,zero_add,one_mul] using
    D.bound 0 ((part A J Z (linear x).p 0).map (diag H 0))

theorem bounds (f : ι → Sample K) (i : ι) (k : ℕ) :
    0 ≤ R.profile f (small Z H) Z i k ∧ R.profile f (small Z H) Z i k ≤ a := by
  rw [Ranks.profile, ← D.value_eq, ← size_pow]
  have pos : 0 < ((powSample (f i) k).n:ℝ)+1 := by positivity
  exact ⟨div_nonneg (D.nonneg _ _) pos.le,
    (div_le_iff₀ pos).mpr ((D.bound _ _).trans_eq (mul_comm _ _))⟩

end Readout
end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.read_kernel
#print axioms Graviterra.Primary.Chain.Readout.value_eq
#print axioms Graviterra.Primary.Chain.Readout.generic_bounds
#print axioms Graviterra.Primary.Chain.Readout.bounds

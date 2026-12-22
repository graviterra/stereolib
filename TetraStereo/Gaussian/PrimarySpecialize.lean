import TetraStereo.Gaussian.PrimaryMixed
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Graviterra — specialization at every power and the generic limit

The generic nullity from the invariant-subspace formula is the cofinite
limit of pencil nullities at ordinary linear factors. For projected
kernels, choosing one arbitrary power of each irreducible and then taking
independent suprema yields the weighted budget.
-/

noncomputable section
namespace Graviterra.Primary
open Polynomial LinearMap Finset Filter Topology
variable {ι : Type*}

/-- If all simultaneous finite choices respect a budget, the same holds
for the sum of their individual suprema. No maximizing power is required. -/
theorem independent_sup (d : ι → ℕ → ℝ) (s : Finset ι) (b : ℝ)
    (H : ∀ n : ι → ℕ, ∑ i ∈ s, d i (n i) ≤ b) :
    ∑ i ∈ s, ⨆ k, d i k ≤ b := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simpa using H (fun _ => 0)
  | @insert a s ha ih =>
    rw [sum_insert ha, ← le_sub_iff_add_le]
    apply ciSup_le
    intro k
    rw [le_sub_comm]
    apply ih
    intro n
    have e := H (Function.update n a k)
    have t : ∑ i ∈ s, d i (Function.update n a k i) = ∑ i ∈ s, d i (n i) := by
      apply sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (show i ≠ a by rintro rfl; exact ha hi)]
    rw [sum_insert ha, Function.update_self, t] at e
    linarith

namespace Chain
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {A J : V →ₗ[K] W}

def linear (a : K) : Sample K where
  p := X - C a
  n := 0
  monic := monic_X_sub_C a
  degree := natDegree_X_sub_C a

theorem linear_pair :
    Pairwise fun a b : K => IsCoprime (linear a).p (linear b).p :=
  fun _ _ h => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit

def powSample (p : Sample K) (k : ℕ) : Sample K where
  p := p.p ^ (k+1)
  n := (p.n+1) * (k+1) - 1
  monic := p.monic.pow _
  degree := by
    rw [natDegree_pow, p.degree, Nat.mul_comm, Nat.sub_add_cancel]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem size_pow (p : Sample K) (k : ℕ) :
    ((powSample p k).n:ℝ)+1 = ((p.n:ℝ)+1)*((k:ℝ)+1) := by
  have h : (powSample p k).n + 1 = (p.n+1)*(k+1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  exact_mod_cast h

namespace Ranks
variable (R : Ranks A J) {U Z : Submodule K V}
  (f : ι → Sample K) (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p)

theorem linear_limit (ok : R.good U) :
    Tendsto (fun a : K => R.inputs 0 (part A J U (X - C a) 0)) cofinite
      (𝓝 (R.generic U)) := by
  have h := (R.summable linear linear_pair ok).tendsto_cofinite_zero
  simpa only [defect,excess,linear,Nat.cast_zero,zero_add,one_mul,sub_add_cancel] using
    h.add_const (R.generic U)

def profile (U Z : Submodule K V) (i : ι) (k : ℕ) :=
  R.projected U Z (powSample (f i) k) / (((f i).n + 1:ℝ) * ((k:ℝ)+1))

def genericRead (U Z : Submodule K V) := R.generic Z - R.generic U

def unitCost (U Z : Submodule K V) (i : ι) (k : ℕ) :=
  (((f i).n+1:ℝ) * ((k:ℝ)+1)) * |R.profile f U Z i k - R.genericRead U Z|

def cost (U Z : Submodule K V) (i : ι) := ⨆ k, R.unitCost f U Z i k

theorem cost_eq (i : ι) (k : ℕ) :
    R.unitCost f U Z i k = |R.discrepancy U Z (powSample (f i) k)| := by
  unfold unitCost profile genericRead discrepancy
  rw [size_pow]
  let d := ((f i).n+1:ℝ) * ((k:ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  change d * |R.projected U Z (powSample (f i) k) / d - (R.generic Z - R.generic U)| =
    |R.projected U Z (powSample (f i) k) - d * (R.generic Z - R.generic U)|
  calc
    _ = |d * (R.projected U Z (powSample (f i) k) / d - (R.generic Z - R.generic U))| := by
      rw [abs_mul,abs_of_pos hd]
    _ = _ := by rw [mul_sub,mul_div_cancel₀ _ hd.ne']

include pair

theorem fixed (s : Finset ι) (ok : R.good U) (okZ : R.good Z) (le : U ≤ Z) (n : ι → ℕ) :
    ∑ i ∈ s, R.unitCost f U Z i (n i) ≤ R.u (Z.map J) := by
  simp_rw [R.cost_eq]
  exact R.shared (fun i => powSample (f i) (n i)) (fun _ _ h => (pair h).pow) s ok okZ le

theorem cost_le (ok : R.good U) (okZ : R.good Z) (le : U ≤ Z) (i : ι) (k : ℕ) :
    R.unitCost f U Z i k ≤ R.cost f U Z i := by
  apply le_ciSup _ k
  refine ⟨R.u (Z.map J), ?_⟩
  rintro _ ⟨m,rfl⟩
  simpa only [sum_singleton] using R.fixed f pair {i} ok okZ le (fun _ => m)

theorem shared_budget (ok : R.good U) (okZ : R.good Z) (le : U ≤ Z) (s : Finset ι) :
    ∑ i ∈ s, R.cost f U Z i ≤ R.u (Z.map J) :=
  independent_sup _ _ _ (R.fixed f pair s ok okZ le)

theorem cost_nonneg (ok : R.good U) (okZ : R.good Z) (le : U ≤ Z) (i : ι) :
    0 ≤ R.cost f U Z i := by
  apply le_trans _ (R.cost_le f pair ok okZ le i 0)
  rw [R.cost_eq]
  exact abs_nonneg _

end Ranks
end Chain
end Graviterra.Primary

#print axioms Graviterra.Primary.independent_sup
#print axioms Graviterra.Primary.Chain.Ranks.linear_limit
#print axioms Graviterra.Primary.Chain.Ranks.shared_budget

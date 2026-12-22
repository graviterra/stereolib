import TetraStereo.Gaussian.PrimaryProfile

/-!
# Graviterra — the kernel-law equivalence

The label p ranges over the monic irreducibles, but this numerical theorem
works on an arbitrary index set. Directness of finite sums is used in the
single bound in Law. The complementary mass belongs to the generic part.
-/

noncomputable section
namespace Graviterra.Primary
open Filter Finset Topology

variable {ι : Type*}

structure Law (ι : Type*) where
  primary : ι → Profile
  direct : ∀ (s : Finset ι) (k : ℕ), ∑ p ∈ s, (primary p).w k ≤ 1

structure Weights (ι : Type*) where
  atom : ι → ℕ → ℝ
  nonneg : ∀ p i, 0 ≤ atom p i
  series : ∀ p, Summable (atom p)
  bound : ∀ s : Finset ι, ∑ p ∈ s, ∑' i, atom p i ≤ 1

namespace Law
variable (D : Law ι)

theorem mass_bound (s : Finset ι) : ∑ p ∈ s, (D.primary p).mass ≤ 1 := by
  have h : Tendsto (fun k => ∑ p ∈ s, (D.primary p).w k)
      atTop (𝓝 (∑ p ∈ s, (D.primary p).mass)) :=
    tendsto_finset_sum s (fun p _ => (D.primary p).tendsto_mass)
  exact le_of_tendsto h (Eventually.of_forall (D.direct s))

def weights : Weights ι where
  atom p := (D.primary p).weight
  nonneg p := (D.primary p).weight_nonneg
  series p := (D.primary p).weight_summable
  bound := D.mass_bound

theorem ext_w {D D' : Law ι} (h : ∀ p k, (D.primary p).w k = (D'.primary p).w k) :
    D = D' := by
  have eq : D.primary = D'.primary := by
    funext p
    have e := funext (h p)
    revert e
    cases D.primary p
    cases D'.primary p
    simp
  cases D
  cases D'
  simp_all

theorem support_iff (p : ι) (i : ℕ) :
    0 < D.weights.atom p i ↔ (D.primary p).step (i+1) < (D.primary p).step i :=
  (D.primary p).support_iff i

end Law

namespace Weights
variable (W : Weights ι)

def mass (p : ι) := ∑' i, W.atom p i
def generic := 1 - ∑' p, W.mass p

theorem mass_nonneg (p : ι) : 0 ≤ W.mass p :=
  tsum_nonneg (W.nonneg p)

theorem mass_le_one (p : ι) : W.mass p ≤ 1 := by
  simpa only [sum_singleton, mass] using W.bound {p}

theorem mass_series : Summable W.mass :=
  summable_of_sum_le W.mass_nonneg W.bound

theorem generic_nonneg : 0 ≤ W.generic :=
  sub_nonneg.mpr (Real.tsum_le_of_sum_le W.mass_nonneg W.bound)

theorem total : W.generic + ∑' p, W.mass p = 1 := sub_add_cancel _ _

theorem joint_series : Summable (fun u : ι × ℕ => W.atom u.1 u.2) :=
  (summable_prod_of_nonneg (fun x => W.nonneg x.1 x.2)).2 ⟨W.series, W.mass_series⟩

theorem total_atoms : W.generic + ∑' u : ι × ℕ, W.atom u.1 u.2 = 1 := by
  rw [W.joint_series.tsum_prod]
  exact W.total

def kernel (p : ι) (k : ℕ) := ∑' i, W.atom p i * share k i

theorem kernel_hasSum (p : ι) (k : ℕ) :
    HasSum (fun i => W.atom p i * share k i) (W.kernel p k) :=
  (Summable.of_nonneg_of_le
    (fun i => mul_nonneg (W.nonneg p i) (share_nonneg k i))
    (fun i => mul_le_of_le_one_right (W.nonneg p i) (share_le_one k i))
    (W.series p)).hasSum

theorem kernel_bound (p : ι) (k : ℕ) : W.kernel p k ≤ W.mass p :=
  (W.kernel_hasSum p k).summable.tsum_le_tsum
    (fun i => mul_le_of_le_one_right (W.nonneg p i) (share_le_one k i)) (W.series p)

theorem step_series (p : ι) (k : ℕ) :
    HasSum (fun i => if k ≤ i then W.atom p i / ((i:ℝ)+1) else 0)
      (W.kernel p (k+1) - W.kernel p k) := by
  apply ((W.kernel_hasSum p (k+1)).sub (W.kernel_hasSum p k)).congr
  intro s
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← mul_sub, share_step]
  split <;> simp [div_eq_mul_inv]

theorem kernel_mono (p : ι) : Monotone (W.kernel p) := by
  apply monotone_nat_of_le_succ
  intro k
  apply sub_nonneg.mp
  rw [← (W.step_series p k).tsum_eq]
  apply tsum_nonneg
  intro i
  split
  · exact div_nonneg (W.nonneg _ _) (by positivity)
  · exact le_rfl

theorem kernel_concave (p : ι) (k : ℕ) :
    W.kernel p (k+2) - W.kernel p (k+1) ≤ W.kernel p (k+1) - W.kernel p k := by
  rw [← (W.step_series p (k+1)).tsum_eq, ← (W.step_series p k).tsum_eq]
  apply (W.step_series p (k+1)).summable.tsum_le_tsum _ (W.step_series p k).summable
  intro i
  by_cases h : k+1 ≤ i
  · simp only [if_pos h, if_pos (show k ≤ i by omega), le_refl]
  rw [if_neg h]
  split
  · exact div_nonneg (W.nonneg _ _) (by positivity)
  · exact le_rfl

def law : Law ι where
  primary p :=
    { w := W.kernel p
      zero := by simp [kernel, share]
      mono := W.kernel_mono p
      concave := W.kernel_concave p
      bound := fun n => (W.kernel_bound p n).trans (W.mass_le_one p) }
  direct s k := (sum_le_sum (fun p _ => W.kernel_bound p k)).trans (W.bound s)

theorem of_law : W.law.weights = W := by
  have ha : W.law.weights.atom = W.atom := by
    funext p
    exact ((W.law.primary p).unique (W.kernel_hasSum p)).symm
  generalize W.law.weights = Z at *
  cases W
  cases Z
  simp_all

end Weights

namespace Law
variable (D : Law ι)

theorem of_weights : D.weights.law = D := by
  apply ext_w
  intro p k
  exact ((D.primary p).recover k).tsum_eq

def equivalence (ι : Type*) : Law ι ≃ Weights ι where
  toFun := weights
  invFun := Weights.law
  left_inv := of_weights
  right_inv := Weights.of_law

theorem step_recovery (p : ι) (k : ℕ) :
    HasSum (fun i => if k ≤ i then D.weights.atom p i / ((i:ℝ)+1) else 0)
      ((D.primary p).step k) := by
  have h := D.weights.step_series p k
  change HasSum _ ((D.weights.law.primary p).step k) at h
  rw [D.of_weights] at h
  exact h

end Law
end Graviterra.Primary

#print axioms Graviterra.Primary.Law.equivalence
#print axioms Graviterra.Primary.Weights.total_atoms
#print axioms Graviterra.Primary.Law.step_recovery

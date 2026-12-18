import TetraStereo.Combinatorics.UniversalMolClarSamplingLaw

/-! # Product testing when each observation is decisive or uninformative -/
namespace TetraStereo.Clar.Sampling
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {Y : Type*} [Fintype Y] {p : Y → ℝ} {j n : ℕ} {w : Y → ℂ} {μ : ℂ} {K : ℝ}
variable {q : Y → ℝ}

def shared (p q : Y → ℝ) := ∑ z, min (p z) (q z)
def erases (p q : Y → ℝ) := ∀ z, p z = q z ∨ p z = 0 ∨ q z = 0

theorem sum_iid (p : Y → ℝ) (n : ℕ) :
    (∑ y, iid p n y) = (∑ z, p z) ^ n := by
  induction n with
  | zero => simp [iid]
  | succ n ih => rw [decompose,pow_succ];simp only [first,←mul_sum,←sum_mul,ih]

theorem erased (h : Law p) (g : Law q) (a : erases p q) (n : ℕ) (y : Fin n → Y) :
    min (iid p n y) (iid q n y) = iid (fun z => min (p z) (q z)) n y := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    obtain ⟨⟨z,t⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Y)).surjective y
    change min (iid p _ (prepend z t)) (iid q _ (prepend z t)) =
      iid _ _ (prepend z t)
    rw [first,first,first,←ih]
    rcases a z with r|r|r
    · rw [r,min_self,min_mul_of_nonneg _ _ (g.nonneg z)]
    · simp [r,min_eq_left (g.nonneg z),min_eq_left (mul_nonneg ((g.product n).nonneg t) (g.nonneg z))]
    simp [r,min_eq_right (h.nonneg z),min_eq_right (mul_nonneg ((h.product n).nonneg t) (h.nonneg z))]

theorem tensor_shared (h : Law p) (g : Law q) (a : erases p q) (n : ℕ) :
    shared (iid p n) (iid q n) = (shared p q) ^ n := by
  simp only [shared,erased h g a,sum_iid]

theorem shared_l1 (h : Law p) (g : Law q) :
    shared p q = 1 - (∑ z, |p z - q z|) / 2 := by
  have t (z : Y) : 2 * min (p z) (q z) = p z + q z - |p z - q z| := by
    rcases le_total (p z) (q z) with k|k
    · rw [min_eq_left k,abs_of_nonpos (sub_nonpos.mpr k)];ring
    rw [min_eq_right k,abs_of_nonneg (sub_nonneg.mpr k)];ring
  have r := sum_congr (show (univ : Finset Y) = univ from rfl) fun z _ => t z
  rw [←mul_sum,←shared,sum_sub_distrib,sum_add_distrib,h.total,g.total] at r
  linarith

assert_kernel_only tensor_shared
assert_kernel_only shared_l1
end
end TetraStereo.Clar.Sampling

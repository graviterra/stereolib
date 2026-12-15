import TetraStereo.Combinatorics.UniversalBinaryHullBase

/-!
# Separation of two opposite coefficient groups in an obtuse star

The second group needs only one strictly positive coefficient. Every
mixed inner product is nonpositive and at least one is strictly negative.
Thus the gap strictly exceeds the distance contributed by the first
group, even at a closed displacement threshold.
-/
namespace TetraStereo.Combinatorics.Universal.Binary.Hull
open HexagonStrip Packing
open scoped InnerProductSpace
noncomputable section

variable {I : Type} [Fintype I]

def rays (p : I → V) (i : I) (u : I → ℝ) : V := ∑ j, u j • (p j - p i)

structure Weights (G : Net I) (i : I) (u : I → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ u j
  support : ∀ j, u j ≠ 0 → G.edge i j
  some_pos : ∃ j, 0 < u j

variable {G : Net I} {p : I → V} {r : ℝ} {i : I} {u v : I → ℝ}

theorem Weights.mass (a : Weights G i u) : 0 < ∑ j, u j := by
  obtain ⟨j, hj⟩ := a.some_pos
  exact Finset.sum_pos' (fun k _ => a.nonneg k) ⟨j, Finset.mem_univ j, hj⟩

theorem Weights.lower_bound (a : Weights G i u) (h : Spare G p r)
    {k : I} (hk : G.edge i k) (uk : u k = 0) :
    (∑ j, u j) * (2*r) ≤ ‖rays p i u‖ := by
  let t := ∑ j, u j
  have ht : 0 < t := a.mass
  have m : Mix G i k (fun j => t⁻¹ * u j) := by
    refine ⟨fun j => mul_nonneg (inv_nonneg.mpr ht.le) (a.nonneg j), ?_, ?_, by simp only [uk, mul_zero]⟩
    · rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ ht.ne'
    · intro j nz
      exact a.support j (right_ne_zero_of_mul nz)
  have bound := h i k hk _ m
  simp only [mul_smul, ← Finset.smul_sum] at bound
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)] at bound
  have z := mul_le_mul_of_nonneg_left bound ht.le
  rw [← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul] at z
  exact z

theorem Weights.cross (a : Weights G i u) (b : Weights G i v) (o : G.Obtuse p)
    (sep : ∀ j, v j ≠ 0 → u j = 0) :
    ⟪rays p i u, rays p i v⟫_ℝ < 0 := by
  obtain ⟨j, hj⟩ := a.some_pos
  obtain ⟨k, hk⟩ := b.some_pos
  have neg (m n : I) (hm : u m ≠ 0) (hn : v n ≠ 0) :
      ⟪u m • (p m-p i), v n • (p n-p i)⟫_ℝ < 0 := by
    have ne : m ≠ n := by
      rintro rfl
      exact hm (sep _ hn)
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg ((a.nonneg m).lt_of_ne hm.symm)
      (mul_neg_of_pos_of_neg ((b.nonneg n).lt_of_ne hn.symm)
        (o i m n (a.support m hm) (b.support n hn) ne))
  have weak (m n : I) : ⟪u m • (p m-p i), v n • (p n-p i)⟫_ℝ ≤ 0 := by
    by_cases hm : u m = 0
    · simp [hm]
    by_cases hn : v n = 0
    · simp [hn]
    exact (neg m n hm hn).le
  rw [rays, rays, sum_inner]
  simp only [inner_sum]
  exact Finset.sum_neg' (fun m _ => Finset.sum_nonpos (fun n _ => weak m n))
    ⟨j, Finset.mem_univ j, Finset.sum_neg' (fun n _ => weak j n)
      ⟨k, Finset.mem_univ k, neg j k hj.ne' hk.ne'⟩⟩

theorem Weights.gap (a : Weights G i u) (b : Weights G i v)
    (h : Spare G p r) (o : G.Obtuse p) (sep : ∀ j, v j ≠ 0 → u j = 0) :
    (∑ j, u j) * (2*r) < ‖rays p i u - rays p i v‖ := by
  obtain ⟨k, hk⟩ := b.some_pos
  have bound := a.lower_bound h (b.support k hk.ne') (sep k hk.ne')
  apply lt_of_le_of_lt bound
  by_contra! le
  have sq := pow_le_pow_left₀ (norm_nonneg _) le 2
  rw [norm_sub_sq_real] at sq
  linarith only [sq, a.cross b o sep, sq_nonneg ‖rays p i v‖]

assert_kernel_only Weights.lower_bound
assert_kernel_only Weights.cross
assert_kernel_only Weights.gap
end
end TetraStereo.Combinatorics.Universal.Binary.Hull

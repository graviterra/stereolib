import TetraStereo.Combinatorics.UniversalBinaryNetwork

/-!
# Exact displacement radius for an ideal tetrahedral network

A convex mixture omitting a neighbor has projection −1/3 along its
unit ray. With four neighbors this lower bound is attained by averaging
the other three. The reconstruction guarantee includes the boundary
radius 1/6 when every site pair is initially farther apart than 1/3.

These are hypotheses on a supplied drawing. Existence of such a drawing
and persistence of its bond lengths under displacement are outside
the conclusions of the theorem.
-/
namespace TetraStereo.Combinatorics.Universal.Binary.Tetra
open HexagonStrip Packing
open scoped InnerProductSpace

variable {I : Type}

structure Ideal (G : Net I) (p : I → V) : Prop where
  unit : ∀ i j, G.edge i j → ‖p j - p i‖ = 1
  dot : ∀ i j k, G.edge i j → G.edge i k → j ≠ k → ⟪p j - p i,p k - p i⟫_ℝ = -1/3

def Four (G : Net I) :=
  ∃ i k a b c, G.edge i k ∧ G.edge i a ∧ G.edge i b ∧ G.edge i c ∧
    k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

variable {G : Net I} {p : I → V} {r : ℝ}

theorem Ideal.obtuse (t : Ideal G p) : G.Obtuse p := by
  intro i j k a b ne
  rw [t.dot i j k a b ne]
  norm_num

variable [Fintype I]

theorem Ideal.spare (t : Ideal G p) : Spare G p (1/6) := by
  intro i k edge w mix
  have projection : ⟪∑ j, w j • (p j-p i),p k-p i⟫_ℝ = -1/3 := by
    rw [sum_inner]
    calc
      _ = ∑ j, w j * (-1/3) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_left]
        by_cases z : w j = 0
        · simp [z]
        have ne : j ≠ k := by
          rintro rfl
          exact z mix.2.2.2
        rw [t.dot _ _ _ (mix.2.2.1 j z) edge ne]
      _ = _ := by rw [← Finset.sum_mul, mix.2.1, one_mul]
  have bound := real_inner_le_norm (∑ j, w j • (p j-p i)) (-(p k-p i))
  rw [inner_neg_right, projection, norm_neg, t.unit _ _ edge, mul_one] at bound
  linarith only [bound]

theorem Ideal.upper (t : Ideal G p) (four : Four G) (s : Spare G p r) : r ≤ 1/6 := by
  classical
  obtain ⟨i,k,a,b,c,ek,ea,eb,ec,ka,kb,kc,ab,ac,bc⟩ := four
  let w (j : I) := (if j = a then (1/3:ℝ) else 0) +
    (if j = b then (1/3:ℝ) else 0) + (if j = c then (1/3:ℝ) else 0)
  have mix : Mix G i k w := by
    refine ⟨?_, ?_, ?_, by simp [w,ka,kb,kc]⟩
    · intro j
      unfold w
      split_ifs <;> norm_num
    · simp [w, Finset.sum_add_distrib]
      norm_num
    · intro j nz
      by_cases x : j = a
      · exact x.symm ▸ ea
      by_cases y : j = b
      · exact y.symm ▸ eb
      by_cases z : j = c
      · exact z.symm ▸ ec
      exact (nz (by simp [w,x,y,z])).elim
  have length : ‖(p a-p i)+(p b-p i)+(p c-p i)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, t.unit _ _ ea,
      t.unit _ _ eb, t.unit _ _ ec, t.dot _ _ _ ea eb ab,
      t.dot _ _ _ ea ec ac, t.dot _ _ _ eb ec bc]
    norm_num
  have z : (∑ j, w j • (p j-p i)) =
      (1/3:ℝ) • ((p a-p i)+(p b-p i)+(p c-p i)) := by
    simp [w, add_smul, Finset.sum_add_distrib, ite_smul, smul_add]
  have lim := s i k ek w mix
  rw [z, norm_smul, length, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)] at lim
  linarith only [lim]

theorem Ideal.spare_iff (t : Ideal G p) (four : Four G) : Spare G p r ↔ r ≤ 1/6 := by
  refine ⟨t.upper four, fun le i k e w m => ?_⟩
  exact (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans (t.spare i k e w m)

omit [Fintype I] in
private theorem clear (c : ∀ i j, i ≠ j → 1/3 < ‖p i-p j‖) (le : r ≤ 1/6) :
    SiteClearance p r := by
  intro i j ne
  linarith only [c i j ne,le]

theorem Ideal.loads_iff (t : Ideal G p) (four : Four G)
    (c : ∀ i j, i ≠ j → 1/3 < ‖p i-p j‖) (hr : 0 ≤ r) :
    Radius.Preserves G.AllForceHulls p r ↔ r ≤ 1/6 := by
  rw [Radius.loads_iff hr, Radius.spare_iff t.obtuse, t.spare_iff four]
  exact and_iff_right_of_imp (clear c)

theorem Ideal.orders_iff [DecidableRel G.edge] (t : Ideal G p) (four : Four G)
    (c : ∀ i j, i ≠ j → 1/3 < ‖p i-p j‖) (hr : 0 ≤ r) :
    Radius.Preserves G.EveryHeight p r ↔ r ≤ 1/6 := by
  rw [Radius.obtuse_orders_iff hr t.obtuse, t.spare_iff four]
  exact and_iff_right_of_imp (clear c)

assert_kernel_only Ideal.obtuse
assert_kernel_only Ideal.spare
assert_kernel_only Ideal.upper
assert_kernel_only Ideal.spare_iff
assert_kernel_only Ideal.loads_iff
assert_kernel_only Ideal.orders_iff
end TetraStereo.Combinatorics.Universal.Binary.Tetra

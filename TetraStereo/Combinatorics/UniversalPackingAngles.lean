import TetraStereo.Combinatorics.UniversalPackingDepth

/-!
# Coupling the junction angles to the bridge angles

The two cosines along a path of three unit bonds force an end separation.
In a subdivided biclique the shell forces at least one such pair close.
The resulting inequality is necessary even without any bridge collision
tests. Junctions need only a one-sided cosine bound.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

theorem three_bonds {a b c d : V} {u v : ℝ} (mid : ‖b-c‖ = 1)
    (first : ⟪a-b,c-b⟫_ℝ ≤ u) (last : ⟪b-c,d-c⟫_ℝ ≤ v) :
    1-u-v ≤ ‖a-d‖ := by
  have f := real_inner_le_norm (a-d) (b-c)
  rw [mid,mul_one,show a-d = (a-b)+(b-c)-(d-c) by abel,inner_sub_left,
    inner_add_left,real_inner_self_eq_norm_sq,mid,real_inner_comm (b-c) (d-c)] at f
  rw [← neg_sub b c,inner_neg_right] at first
  rw [show (a-b)+(b-c)-(d-c) = a-d by abel] at f
  linarith only [f,first,last]

structure Cage (P Q : Fin 3 → V) (M : Fin 3 → Fin 3 → V) (δ ε : ℝ) : Prop where
  left : ∀ i j, ‖P i-M i j‖ = 1
  right : ∀ i j, ‖Q j-M i j‖ = 1
  clearP : ∀ i k, i ≠ k → 1 ≤ ‖P i-P k‖
  clearQ : ∀ j k, j ≠ k → 1 ≤ ‖Q j-Q k‖
  bridge : ∀ i j, |⟪P i-M i j,Q j-M i j⟫_ℝ + 1/3| ≤ δ
  bendP : ∀ i j k, k ≠ j → ⟪M i k-P i,M i j-P i⟫_ℝ ≤ -1/3+ε
  bendQ : ∀ i j k, k ≠ i → ⟪M k j-Q j,M i j-Q j⟫_ℝ ≤ -1/3+ε

variable {P Q : Fin 3 → V} {M : Fin 3 → Fin 3 → V} {δ ε : ℝ}

theorem Cage.span (h : Cage P Q M δ ε) (i j : Fin 3) :
    ‖P i-Q j‖^2 ∈ Set.Icc (8/3-2*δ) (8/3+2*δ) := by
  have d := norm_sub_sq_real (P i-M i j) (Q j-M i j)
  rw [sub_sub_sub_cancel_right,h.left,h.right] at d
  obtain ⟨a,b⟩ := abs_le.mp (h.bridge i j)
  constructor <;> linarith

theorem Cage.trade (h : Cage P Q M δ ε) (hw : δ < 1/4) :
    (max 0 (5/3-δ-ε))^2 ≤ 4/3 + 17*δ/4 := by
  have far {a b c d : V} (mid : ‖c-b‖ = 1)
      (f : ⟪a-b,c-b⟫_ℝ + 1/3 ≤ δ) (l : ⟪b-c,d-c⟫_ℝ ≤ -1/3+ε) :
      (max 0 (5/3-δ-ε))^2 ≤ ‖a-d‖^2 := by
    rw [norm_sub_rev] at mid
    have g := three_bonds (u:=-1/3+δ) mid (by linarith only [f]) l (a:=a)
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le (norm_nonneg _) (by linarith)) 2
  have fp (i j k : Fin 3) (hk : k ≠ i) :=
    far (h.right k j) (abs_le.mp (h.bridge k j)).2 (h.bendQ i j k hk)
  have fq (i j k : Fin 3) (hk : k ≠ j) :
      (max 0 (5/3-δ-ε))^2 ≤ ‖Q k-M i j‖^2 := by
    apply far (h.left i k) _ (h.bendP i j k hk)
    rw [real_inner_comm]
    exact (abs_le.mp (h.bridge i k)).2
  have r := depth P Q M (c:=1) (by norm_num) (by linarith) h.span h.clearP h.clearQ
    h.left h.right fp fq
  linarith only [r]

def jointFloor : ℝ := (393-Real.sqrt 124497)/288

theorem jointFloor_interval : 0.13943984683 < jointFloor ∧ jointFloor < 0.13943984684 := by
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 124497)
  have n := Real.sqrt_nonneg 124497
  unfold jointFloor
  constructor <;> nlinarith

theorem Cage.common (h : Cage P Q M δ δ) : jointFloor ≤ δ := by
  by_contra! bad
  have r := lt_trans bad jointFloor_interval.2
  have t := h.trade (by linarith)
  rw [max_eq_right (by linarith : 0 ≤ (5/3:ℝ)-δ-δ)] at t
  have eq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 124497)
  unfold jointFloor at bad
  have k : Real.sqrt 124497 < 393-288*δ := by linarith only [bad]
  nlinarith only [t,eq,pow_lt_pow_left₀ k (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)]

assert_kernel_only three_bonds
assert_kernel_only Cage.span
assert_kernel_only Cage.trade
assert_kernel_only jointFloor_interval
assert_kernel_only Cage.common
end
end TetraStereo.Combinatorics.Universal.Packing

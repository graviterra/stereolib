import TetraStereo.Combinatorics.UniversalChoiceDualWeights
import TetraStereo.Combinatorics.UniversalChoiceDualCoordinates

/-! # The exact coefficient budget at a realized reference

A local bound on distance tables in arbitrary dimension extends to
the entire measurement cone by convexity. The dual of the maximum
coordinate error is the sum of absolute weights, including for an
empty measurement list.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Dual
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem spread {S : Set (E × ℝ)} {a : E} {b K ρ : ℝ}
    (hc : Convex ℝ S) (ref : (a,b) ∈ S) (pos : 0 < ρ)
    (local' : ∀ p ∈ S, ‖p.1 - a‖ < ρ → p.2 ≤ b + K * ‖p.1 - a‖) :
    ∀ p ∈ S, p.2 ≤ b + K * ‖p.1 - a‖ := by
  rintro ⟨x,y⟩ hp
  let t := min 1 (ρ / (‖x-a‖+1))
  have ht : 0 < t := lt_min one_pos (by positivity)
  have le : t ≤ 1 := min_le_left _ _
  have small : t * ‖x-a‖ < ρ := by
    have u : t ≤ ρ / (‖x-a‖+1) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0 < ‖x-a‖+1)).mp u
    linarith only [h,ht]
  have mem := hc hp ref ht.le (sub_nonneg.mpr le) (by ring : t + (1-t) = 1)
  have h := local' _ mem
  change ‖t • x + (1-t) • a - a‖ < ρ → t*y + (1-t)*b ≤
    b + K * ‖t • x + (1-t) • a - a‖ at h
  rw [show t • x + (1-t) • a - a = t • (x-a) by module,
    norm_smul,Real.norm_of_nonneg ht.le] at h
  change y ≤ b + K * ‖x-a‖
  apply le_of_mul_le_mul_left _ ht
  linarith only [h small]

variable {M I : Type} [Fintype M]

noncomputable def applyWeights (w : M → ℝ) : (M → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, w i * x i
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm]

theorem hasWeights (f : (M → ℝ) →ₗ[ℝ] ℝ) : ∃ w, applyWeights w = f := by
  classical
  refine ⟨fun i => f (Pi.single i 1),?_⟩
  apply LinearMap.ext
  intro x
  change (∑ i, f (Pi.single i 1) * x i) = f x
  conv_rhs => rw [← Finset.univ_sum_single x,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq : Pi.single i (x i) = (x i) • (Pi.single i 1 : M → ℝ) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    simp [h]
  rw [eq,map_smul,smul_eq_mul,mul_comm]

theorem weights_budget (w : M → ℝ) {K : ℝ} (hk : 0 ≤ K) :
    (∀ x, |applyWeights w x| ≤ K * ‖x‖) ↔ (∑ i, |w i|) ≤ K := by
  constructor
  · intro h
    let x : M → ℝ := fun i => if 0 ≤ w i then 1 else -1
    have norm : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by
      intro i
      unfold x
      split <;> simp)
    have e : applyWeights w x = ∑ i, |w i| := by
      apply Finset.sum_congr rfl
      intro i _
      unfold x
      split
      · rename_i h
        rw [abs_of_nonneg h,mul_one]
      rename_i h
      rw [abs_of_neg (not_le.mp h),mul_neg_one]
    rw [← e]
    exact (le_abs_self _).trans ((h x).trans (mul_le_of_le_one_right hk norm))
  intro h x
  change |∑ i, w i * x i| ≤ K * ‖x‖
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,← Real.norm_eq_abs (x i)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)

theorem local_iff (edges : M → I × I) (target : I × I) (s : ℝ) {a : M → ℝ} {b K ρ : ℝ}
    (ref : (a,b) ∈ traces (scalar edges target s)) (hk : 0 ≤ K) (pos : 0 < ρ) :
    (∀ p ∈ traces (scalar edges target s), ‖p.1 - a‖ < ρ →
      p.2 ≤ b + K * ‖p.1 - a‖) ↔ ∃ w, Controls edges target s a b K w := by
  have scale : ∀ (r : ℝ) x, ∃ y, scalar edges target s y = r^2 • scalar edges target s x :=
    fun r x => ⟨_,scalar_scale edges target s r x⟩
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (traces_iff scale ref hk).mp (spread (convex_traces scale) ref pos h)
    obtain ⟨w,rfl⟩ := hasWeights f
    exact ⟨w,hf.1,(weights_budget w hk).mp hf.2.1,hf.2.2⟩
  rintro ⟨w,e,t,u⟩ p hp _
  exact (traces_iff scale ref hk).mpr ⟨applyWeights w,e,(weights_budget w hk).mpr t,u⟩ p hp

assert_kernel_only spread
assert_kernel_only hasWeights
assert_kernel_only weights_budget
assert_kernel_only local_iff
end TetraStereo.Combinatorics.Universal.Choice.Dual

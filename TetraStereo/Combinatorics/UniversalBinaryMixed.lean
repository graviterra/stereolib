import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Making a prescribed mixed relation visible from a height

With at most four active rays, fix one nonzero coefficient as a pivot.
If the other readings determine a normal, dimension three lets us
prescribe them arbitrarily. The pivot reading follows from balance.
Otherwise a common orthogonal direction lets us move all rays slightly
with balanced, strictly negative heights. The relation is unchanged.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonStrip
open scoped InnerProductSpace
variable {I : Type} [Fintype I] {v : I → V} {w : I → ℝ}

theorem negative_readings (pos : ∃ j, 0 < w j) (neg : ∃ j, w j < 0) :
    ∃ f : I → ℝ, (∀ j, f j < 0) ∧ ∑ j, w j * f j = 0 := by
  let a (j : I) := if 0 < w j then w j else 0
  let b (j : I) := if 0 < w j then 0 else w j
  let A := ∑ j, a j
  let B := ∑ j, b j
  obtain ⟨i,hi⟩ := pos
  obtain ⟨k,hk⟩ := neg
  have hA : 0 < A := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ i,by simp [a,hi]⟩
    unfold a
    split <;> linarith
  have hB : B < 0 := by
    refine Finset.sum_neg' (fun j _ => ?_) ⟨k,Finset.mem_univ k,by simpa [b,hk.not_gt]⟩
    unfold b
    split <;> linarith
  refine ⟨fun j => if 0 < w j then B else -A,?_,?_⟩
  · intro j
    dsimp only
    split
    · exact hB
    exact neg_neg_of_pos hA
  calc
    _ = ∑ j, (a j * B - b j * A) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : 0 < w j <;> simp [a,b,h]
    _ = 0 := by
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul]
      exact sub_eq_zero.mpr (mul_comm A B)

private theorem pivot {k : I} {f : I → ℝ} {d : V} (hk : w k ≠ 0)
    (dep : ∑ j, w j • v j = 0) (eq : ∑ j, w j * f j = 0)
    (others : ∀ j, w j ≠ 0 → j ≠ k → ⟪d,v j⟫_ℝ = f j) :
    ∀ j, w j ≠ 0 → ⟪d,v j⟫_ℝ = f j := by
  classical
  intro j sj
  by_cases n : j = k
  · subst j
    have s := congrArg (fun x : V => ⟪d,x⟫_ℝ) dep
    simp only [inner_sum,real_inner_smul_right,inner_zero_right] at s
    have h : ∑ j, (w j * ⟪d,v j⟫_ℝ - w j * f j) = 0 := by
      rw [Finset.sum_sub_distrib,s,eq,sub_zero]
    rw [Finset.sum_eq_single k] at h
    · exact mul_left_cancel₀ hk (sub_eq_zero.mp h)
    · intro l _ ne
      by_cases z : w l = 0
      · simp [z]
      rw [others l z ne,sub_self]
    · simp
  exact others j sj n

private theorem move_normal {ε : ℝ} {d : V} {f : I → ℝ} (hd : d ≠ 0)
    (normal : ∀ j, w j ≠ 0 → ⟪d,v j⟫_ℝ = 0)
    (dep : ∑ j, w j • v j = 0) (bal : ∑ j, w j * f j = 0)
    (hf : ∀ j, f j < 0) (slack : 0 < ε) :
    ∃ u : I → V, (∀ j, ‖u j-v j‖ < ε) ∧ (∑ j, w j • u j = 0) ∧
      ∀ j, w j ≠ 0 → ⟪d,u j⟫_ℝ < 0 := by
  let M := ∑ j, ‖f j • d‖
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let t := ε/(M+1)
  have ht : 0 < t := div_pos slack (by positivity)
  refine ⟨fun j => v j + t • (f j • d),?_,?_,?_⟩
  · intro j
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
    have le : ‖f j • d‖ ≤ M :=
      Finset.single_le_sum (f:=fun k => ‖f k • d‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h : t*(M+1) = ε := div_mul_cancel₀ _ (by positivity)
    exact (mul_lt_mul_of_pos_left (le.trans_lt (lt_add_one _)) ht).trans_eq h
  · simp only [smul_add,Finset.sum_add_distrib,dep,zero_add]
    have swap (j : I) : w j • t • f j • d = (w j * f j) • (t • d) := by module
    simp only [swap,← Finset.sum_smul,bal,zero_smul]
  · intro j ne
    rw [inner_add_right,normal j ne,zero_add,real_inner_smul_right,real_inner_smul_right]
    exact mul_neg_of_pos_of_neg ht
      (mul_neg_of_neg_of_pos (hf j) (real_inner_self_pos.mpr hd))

theorem mixed_dense {s : Finset I} {ε : ℝ} (size : s.card ≤ 4)
    (support : ∀ j, w j ≠ 0 → j ∈ s) (pos : ∃ j, 0 < w j) (neg : ∃ j, w j < 0)
    (dep : ∑ j, w j • v j = 0) (slack : 0 < ε) :
    ∃ u : I → V, ∃ d : V, (∀ j, ‖u j-v j‖ < ε) ∧ (∑ j, w j • u j = 0) ∧
      ∀ j, w j ≠ 0 → ⟪d,u j⟫_ℝ < 0 := by
  classical
  obtain ⟨f,hf,bal⟩ := negative_readings pos neg
  obtain ⟨k,hk⟩ := pos
  let a := s.erase k
  let L : V →ₗ[ℝ] (↥a → ℝ) := {
    toFun := fun d j => ⟪d,v j⟫_ℝ
    map_add' := fun x y => by ext j; exact inner_add_left _ _ _
    map_smul' := fun c x => by ext j; exact real_inner_smul_left _ _ _
  }
  have read {d : V} {g : I → ℝ} (h : L d = fun j : ↥a => g j) :
      ∀ j, w j ≠ 0 → j ≠ k → ⟪d,v j⟫_ℝ = g j :=
    fun j sj ne => congrFun h ⟨j,Finset.mem_erase.mpr ⟨ne,support j sj⟩⟩
  by_cases inj : Function.Injective L
  · have dim : Module.finrank ℝ (↥a → ℝ) ≤ Module.finrank ℝ V := by
      rw [Module.finrank_pi,Fintype.card_coe,show Module.finrank ℝ V = 3 from
        finrank_euclideanSpace_fin]
      unfold a
      rw [Finset.card_erase_of_mem (support k hk.ne')]
      omega
    have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) dim
    obtain ⟨d,hd⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
      (fun j : ↥a => f j)
    have read_all := pivot hk.ne' dep bal (read (g:=f) hd)
    exact ⟨v,d,by simpa using (fun _ : I => slack),dep,
      fun j sj => (read_all j sj).trans_lt (hf j)⟩
  obtain ⟨x,y,same,ne⟩ := Function.not_injective_iff.mp inj
  have zero : L (x-y) = fun _ => 0 := by rw [map_sub,same,sub_self]; rfl
  have normal := pivot (f:=fun _ => 0) hk.ne' dep (by simp) (read (g:=fun _ => 0) zero)
  obtain ⟨u,bound,balance,visible⟩ := move_normal (sub_ne_zero.mpr ne) normal dep bal hf slack
  exact ⟨u,x-y,bound,balance,visible⟩

assert_kernel_only negative_readings
assert_kernel_only mixed_dense
end TetraStereo.Combinatorics.Universal.Binary

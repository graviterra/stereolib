import TetraStereo.Engine.RingRotorSplitBiasNewHReject

/-! # From a product summability implication to a uniform one-coordinate bound -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

open Power Affinity


namespace Amplify
variable {X : Type*} {e h : X → ℝ} {K : ℝ}

/-- An integer block with total energy in [1,1+K]. -/
theorem copies {z : ℝ} (hz : 0 < z) (hu : z ≤ K) :
    ∃ m : ℕ, 0 < m ∧ 1 ≤ m*z ∧ m*z ≤ 1+K := by
  refine ⟨⌊1/z⌋₊+1,Nat.succ_pos _,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  constructor
  · exact (div_le_iff₀ hz).mp (Nat.lt_floor_add_one (1/z)).le
  · rw [add_mul,one_mul]
    exact add_le_add ((le_div_iff₀ hz).mp (Nat.floor_le (by positivity))) hu

def block {m : ℕ → ℕ} (f : ℕ → ℝ) (i : Σ n, Fin (m n)) := f i.1

theorem summable_block (m : ℕ → ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    Summable (block (m := m) f) ↔ Summable (fun n => m n * f n) := by
  rw [summable_sigma_of_nonneg (f := block (m := m) f) (fun i => hf i.1)]
  have hs (n : ℕ) : Summable (fun i : Fin (m n) => block (m := m) f ⟨n,i⟩) :=
    (hasSum_fintype _).summable
  rw [and_iff_right hs]
  simp only [block,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]

theorem bound (he : ∀ i, 0 ≤ e i) (hu : ∀ i, e i ≤ K) (hh : ∀ i, 0 ≤ h i)
    (hs : ∀ f : ℕ → X, Summable (h ∘ f) → Summable (e ∘ f)) :
    ∃ c > 0, ∀ i, c * e i ≤ h i := by
  classical
  by_contra! bad
  let a := fun n : ℕ => (1/2:ℝ)^n
  choose f hf using fun n => bad (a n) (by unfold a; positivity)
  have hp (n) : 0 < e (f n) := by
    have hr := (hh _).trans_lt (hf n)
    exact pos_of_mul_pos_right hr (by unfold a; positivity)
  choose m hm hl hK using fun n => copies (hp n) (hu _)
  let I := Σ n, Fin (m n)
  haveI : Infinite I :=
    Infinite.of_injective (fun n : ℕ => (⟨n,⟨0,hm n⟩⟩ : I))
      (fun _ _ heq => congrArg Sigma.fst heq)
  let j : ℕ ≃ I := nonempty_equiv_of_countable.some
  have ha : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ht : Summable (block (m := m) (h ∘ f)) := by
    rw [summable_block m (f := h ∘ f) (fun n => hh (f n))]
    apply Summable.of_nonneg_of_le _ _ (ha.mul_right (1+K))
    · intro n
      exact mul_nonneg (Nat.cast_nonneg _) (hh _)
    intro n
    refine (mul_le_mul_of_nonneg_left (hf n).le (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hK n) (by unfold a; positivity)
  have hn : Summable (block (m := m) (e ∘ f)) := by
    apply j.summable_iff.mp
    exact hs (fun n => f (j n).1) (j.summable_iff.mpr ht)
  rw [summable_block m (f := e ∘ f) (fun n => he (f n))] at hn
  obtain ⟨n,hn'⟩ := (hn.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)).exists
  exact (not_lt.mpr (hl n)) hn'

assert_kernel_only bound
end Amplify
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

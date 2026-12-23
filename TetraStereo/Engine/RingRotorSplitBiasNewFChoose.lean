import TetraStereo.Engine.RingRotorSplitBiasNewFSeries

/-! # A measurable finite tournament with exponential weights -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

theorem select_min {X J : Type*} [MeasurableSpace X] [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J] (f : J → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (I : Finset J) (hn : I.Nonempty) :
    ∃ g : X → J, Measurable g ∧ ∀ x, g x ∈ I ∧ ∀ i ∈ I, f (g x) x ≤ f i x := by
  classical
  induction I using Finset.induction with
  | empty => simp at hn
  | @insert i I hi ih =>
    by_cases hI : I.Nonempty
    · obtain ⟨g,hg,h⟩ := ih hI
      have hm : Measurable (fun x => f (g x) x) := by
        have hh : Measurable (fun p : J × X => f p.1 p.2) :=
          measurable_from_prod_countable_right hf
        exact hh.comp (hg.prodMk measurable_id)
      let A := {x | f i x ≤ f (g x) x}
      refine ⟨A.piecewise (fun _ => i) g,Measurable.piecewise
        (measurableSet_le (hf i) hm) measurable_const hg,?_⟩
      intro x
      by_cases hx : x ∈ A
      · rw [piecewise_eq_of_mem _ _ _ hx]
        refine ⟨Finset.mem_insert_self _ _,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact le_rfl
        · exact le_trans hx ((h x).2 j hj)
      · rw [piecewise_eq_of_notMem _ _ _ hx]
        refine ⟨Finset.mem_insert_of_mem (h x).1,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact le_of_not_ge hx
        · exact (h x).2 j hj
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
      exact ⟨fun _ => i,measurable_const,by simp⟩

def opinion (s b : ι → ℝ) (ρ : ℝ) (i j : ℤ) (x : ι → ℝ) :=
  P.stat s (fun n => b n*(i*ρ)) (fun n => b n*(j*ρ)) x

def scoreSum (s b : ι → ℝ) (ρ : ℝ) (I : Finset ℤ) (i : ℤ) (x : ι → ℝ) :=
  ∑ j ∈ I, |(i:ℝ)*ρ-j*ρ| * exp (P.opinion s b ρ i j x)

theorem score_control (s b : ι → ℝ) (ρ : ℝ) (I : Finset ℤ) {i j : ℤ}
    (hi : i ∈ I) (hj : j ∈ I) (x : ι → ℝ)
    (h : P.scoreSum s b ρ I j x ≤ P.scoreSum s b ρ I i x) :
    |(j:ℝ)*ρ-i*ρ| ≤ P.scoreSum s b ρ I i x := by
  have hp (a k : ℤ) (hk : k ∈ I) (he : 0 ≤ P.opinion s b ρ a k x) :
      |(a:ℝ)*ρ-k*ρ| ≤ P.scoreSum s b ρ I a x := by
    refine (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp_iff.mpr he)).trans ?_
    exact Finset.single_le_sum (f := fun n : ℤ => |(a:ℝ)*ρ-n*ρ| * exp (P.opinion s b ρ a n x))
      (fun _ _ => by positivity) hk
  rcases le_total 0 (P.opinion s b ρ i j x) with he|he
  · rw [abs_sub_comm]
    exact hp i j hj he
  · apply le_trans _ h
    apply hp j i hi
    unfold opinion
    rw [P.stat_flip]
    exact neg_nonneg.mpr he

variable [IsProbabilityMeasure P.law]

theorem score_selector (s b : ι → ℝ) (ρ : ℝ) {I : Finset ℤ} (hI : I.Nonempty) :
    ∃ g : (ι → ℝ) → ℝ, Measurable g ∧
      ∀ x i, i ∈ I → |g x-(i:ℝ)*ρ| ≤ P.scoreSum s b ρ I i x := by
  have h (i : ℤ) : Measurable (P.scoreSum s b ρ I i) :=
    Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (P.stat_meas _ _ _).exp
  obtain ⟨g,hg,h⟩ := select_min _ h I hI
  exact ⟨fun x => (g x:ℝ)*ρ,by fun_prop,
    fun x i hi => P.score_control s b ρ I hi (h x).1 x ((h x).2 _ hi)⟩

assert_kernel_only score_selector
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

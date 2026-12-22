import TetraStereo.Engine.RingRotorSplitBiasNewTestDense

/-! # Joint recovery of all cells of a common finite partition -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open scoped symmDiff
variable {δ ε : ℝ} {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    {W : (n : ℕ) → ℝ → Measure (RangeData × Y n)} [∀ n d, IsProbabilityMeasure (W n d)]

variable [IsProbabilityMeasure μ] {P : Process μ ℱ B}

theorem joint.predict (hw : joint P W) (hr : reads W) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ g : Y n → Tag ε, Measurable g ∧
      ∀ d ∈ Icc (1:ℝ) 2, (W n d).real (mismatch P g) ≤ ε := by
  classical
  let D := (Fintype.card (Tag ε) : ℝ)
  have hd : 0 < D := by unfold D; positivity
  have ht : ∀ᶠ n in atTop, ∀ i : Tag ε, ∃ U : Set (Y n), MeasurableSet U ∧
      ∀ d ∈ Icc (1:ℝ) 2, (W n d).real (errors (cell P ε i) U) ≤ ε/D :=
    eventually_all.mpr fun i => (hw.classify hr (cell_meas P ε i)).2 _ (div_pos he hd)
  filter_upwards [ht] with n hn
  choose U hu hc using hn
  let F : Y n → Tag ε → Bool := fun y i => if y ∈ U i then true else false
  let G : Tag ε → Tag ε → Bool := fun k i => if k = i then true else false
  have hi : Function.Injective G := by
    intro k l hk
    simpa [G] using congrFun hk l
  have hm : Measurable F := by
    refine measurable_pi_lambda _ fun i => ?_
    exact Measurable.ite (hu i) measurable_const measurable_const
  let g := Function.invFun G ∘ F
  refine ⟨g,(measurable_of_countable _).comp hm,fun d h => ?_⟩
  have hs : mismatch P g ⊆ ⋃ i, errors (cell P ε i) (U i) := by
    intro p
    contrapose!
    intro hp
    have hg : F p.2 = G (mark P ε p.1) := by
      funext i
      have ht := (errors_iff (S := cell P ε i) (U := U i) p).mp
        (fun h => hp (mem_iUnion.mpr ⟨i,h⟩))
      have hu' : p.2 ∈ U i ↔ mark P ε p.1 = i := ht.symm
      simp [F,G,hu']
    exact not_not.mpr (show g p.2 = mark P ε p.1 by
      rw [show g p.2 = Function.invFun G (F p.2) from rfl,hg,Function.leftInverse_invFun hi])
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le ..).trans
    ((Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i d h).trans_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel₀ ε hd.ne'

assert_kernel_only joint.predict
end Panel
end TetraStereo.Engine.RingSaddle.Wiener

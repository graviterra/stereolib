import TetraStereo.Engine.RingRotorSplitResolutionPacking

/-! # Directed experiment comparison in the event convention for total variation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Resolution

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def feasible (U : ℝ → Measure X) (V : ℝ → Measure Y) (e : ℝ) : Prop :=
  0 ≤ e ∧ ∃ K : Kernel X Y, IsMarkovKernel K ∧ ∀ δ ∈ Icc (1:ℝ) 2,
    ∀ E : Set Y, MeasurableSet E → |(K ∘ₘ U δ).real E - (V δ).real E| ≤ e

def deficiency (U : ℝ → Measure X) (V : ℝ → Measure Y) : ℝ :=
  sInf {e : ℝ | feasible U V e}

variable {U : ℝ → Measure X} {V : ℝ → Measure Y}

theorem upper {e : ℝ} (he : feasible U V e) : deficiency U V ≤ e :=
  csInf_le ⟨0,fun _ h => h.1⟩ he

theorem one (U : ℝ → Measure X) (V : ℝ → Measure Y)
    [∀ δ, IsProbabilityMeasure (U δ)] [∀ δ, IsProbabilityMeasure (V δ)] :
    feasible U V 1 := by
  refine ⟨zero_le_one, Kernel.const X (V 1), inferInstance, ?_⟩
  intro δ _ E _
  exact abs_sub_le_iff.mpr
    ⟨sub_le_self _ measureReal_nonneg |>.trans measureReal_le_one,
     sub_le_self _ measureReal_nonneg |>.trans measureReal_le_one⟩

theorem bounds (U : ℝ → Measure X) (V : ℝ → Measure Y)
    [∀ δ, IsProbabilityMeasure (U δ)] [∀ δ, IsProbabilityMeasure (V δ)] :
    deficiency U V ∈ Icc (0:ℝ) 1 :=
  ⟨le_csInf ⟨1,one U V⟩ (fun _ h => h.1),upper (one U V)⟩

open Wiener
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} [IsProbabilityMeasure μ]

/-- Testing finitely many drift values bounds the simulation error below.
The comparison is against every Markov kernel on the entire curve. -/
theorem pack_lower (P : Process μ ℱ B) [∀ δ, IsProbabilityMeasure (V δ)]
    {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) (hd : ∀ i, d i ∈ Icc (1:ℝ) 2)
    (E : Fin n → Set Y) (hE : ∀ i, MeasurableSet (E i))
    (hp : Pairwise fun i j => Disjoint (E i) (E j))
    {b : ℝ} (h : ∀ i, 1 - b ≤ (V (d i)).real (E i)) :
    1 - b - 2/n ≤ deficiency P.curveLaw V := by
  apply le_csInf ⟨1,one P.curveLaw V⟩
  rintro e ⟨_,K,hK,he⟩
  have hs : ∑ _i : Fin n, (1 - b - e) ≤ 2 := by
    apply le_trans _ (P.packing K d hd E hE hp)
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [(abs_le.mp (he (d i) (hd i) _ (hE i))).1,h i]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [sub_le_comm]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr (by linarith)

assert_kernel_only bounds
assert_kernel_only pack_lower
end TetraStereo.Engine.RingSaddle.Resolution

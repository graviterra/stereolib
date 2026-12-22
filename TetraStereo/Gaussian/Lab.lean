import TetraStereo.Gaussian.Born
import TetraStereo.Gaussian.TensorWindow
import TetraStereo.Gaussian.Game
import TetraStereo.Gaussian.Shots
import TetraStereo.Gaussian.SequentialTrine

/-! End-to-end conditional testing theorem. The physical bridge is an
explicit hypothesis. The rank integrals refer to unselected draws, whereas
the data distribution can vary by history and condition on a window. -/
noncomputable section
open MeasureTheory
namespace GaussianNoise.Lab
open TensorWindow Game

variable {Ω M H : Type*} [MeasurableSpace Ω] [AddCommGroup M] [Module ℂ M]
  [FiniteDimensional ℂ M] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def plane (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (p : ℝ) :=
  ∃ (x y z a b c : H) (s t u : ℝ), ‖x‖^2 = 1 ∧ ‖y‖^2 = 1 ∧ ‖z‖^2 = 1 ∧
    ‖a‖ ≤ s ∧ s ≤ 1 ∧ ‖b‖ ≤ t ∧ t ≤ 1 ∧ ‖c‖ ≤ u ∧ u ≤ 1 ∧
    p = (6 + margin s a x y z + margin t b y z x + margin u c z x y)/9

theorem replicated_test (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Ω) (A B C : Ω → Submodule ℂ M)
    (hp : Integrable (fun w => rank (A w ⊔ B w)) μ)
    (ht : Integrable (fun w => rank (A w ⊔ B w ⊔ C w)) μ)
    {s : ℝ} (pair : ∫ w, rank (A w ⊔ B w) ∂μ = s)
    (triple : ∫ w, rank (A w ⊔ B w ⊔ C w) ∂μ = s)
    (ν : List Bool → Measure Ω) (prob : ∀ h, IsProbabilityMeasure (ν h))
    (ac : ∀ h, ν h ≪ μ)
    (q : List Bool → Ω → ℝ) (hi : ∀ h, Integrable (q h) (ν h))
    (bridge : ∀ h, ∀ᵐ w ∂ν h, C w ≤ A w ⊔ B w → plane H (q h w))
    (p : List Bool → ℝ) (cal : ∀ h, 0 ≤ p h ∧ p h ≤ (∫ w, q h w ∂ν h) + 1/60) :
    Shots.reject p 400 [] 0 ≤ 1/1000000 := by
  have inc := containment A B C hp ht pair triple
  refine Shots.false_rejection p fun h => ⟨(cal h).1, (cal h).2.trans ?_⟩
  haveI := prob h
  have hq : q h ≤ᵐ[ν h] fun _ => (5/6:ℝ) := by
    filter_upwards [(ac h).ae_le inc, bridge h] with w hw hb
    obtain ⟨x,y,z,a,b,c,s,t,u,hx,hy,hz,ha,hs,hd,ht,hc,hu,eq⟩ := hb hw
    rw [eq]
    exact plane_ceiling x y z a b c s t u hx hy hz ha hs hd ht hc hu
  have hi' := integral_mono_ae (hi h) (integrable_const _) hq
  rw [integral_const, probReal_univ, one_smul] at hi'
  exact add_le_add_left hi' _

open Sequential.Trine

def transition (i j : Fin 3) :=
  tr (line i true * line j true * line i true) / tr (line i true)

theorem trine_table (i j : Fin 3) :
    transition i j = if i = j then 1 else 1/4 := by
  unfold transition
  split
  · subst j
    rw [(line_projection i true).idem, (line_projection i true).idem, half_rank]
    norm_num
  · rename_i h
    exact conditional h true true

theorem tensor_prediction :
    (∑ i : Fin 3, ∑ j : Fin 3, if i = j then transition i j ^ 2
      else 1 - transition i j ^ 2) / 9 = 23/24 := by
  simp_rw [trine_table]
  norm_num [Fin.sum_univ_succ, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide]

#print axioms replicated_test
#print axioms trine_table
#print axioms tensor_prediction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem from_projectors {A B C : Submodule ℂ V} {p : ℝ}
    (obs : Born.realization A B C p) (le : C ≤ A ⊔ B) : plane Born.H p := by
  obtain ⟨e,f,x,y,z,T,U,D,ab,frame,hx,hy,hz,ux,uy,uz,ht,hu,hd,rfl⟩ := obs
  obtain ⟨a,ha,pa⟩ := Born.project ((le_sup_left.trans ab) hx) ux frame
  obtain ⟨b,hb,pb⟩ := Born.project ((le_sup_right.trans ab) hy) uy frame
  obtain ⟨c,hc,pc⟩ := Born.project ((le.trans ab) hz) uz frame
  refine ⟨a,b,c,Born.signal (T e) (T f),Born.signal (U e) (U f),Born.signal (D e) (D f),
    _,_,_,ha,hb,hc,Born.signal_le _ _,ht,Born.signal_le _ _,hu,Born.signal_le _ _,hd,?_⟩
  unfold Born.score margin
  rw [pa T,pb T,pc T,pa U,pb U,pc U,pa D,pb D,pc D]

/-- Input data for each history are nine squared norms of the same three
vectors under the same three preparation maps. The selected law must be
absolutely continuous with respect to the unselected one. -/
theorem calibrated_test [FiniteDimensional ℂ V]
    (μ : Measure Ω) (A B C : Ω → Submodule ℂ V)
    (hp : Integrable (fun w => rank (A w ⊔ B w)) μ)
    (ht : Integrable (fun w => rank (A w ⊔ B w ⊔ C w)) μ)
    {s : ℝ} (pair : ∫ w, rank (A w ⊔ B w) ∂μ = s)
    (triple : ∫ w, rank (A w ⊔ B w ⊔ C w) ∂μ = s)
    (ν : List Bool → Measure Ω) (prob : ∀ h, IsProbabilityMeasure (ν h))
    (ac : ∀ h, ν h ≪ μ)
    (q : List Bool → Ω → ℝ) (hi : ∀ h, Integrable (q h) (ν h))
    (obs : ∀ h, ∀ᵐ w ∂ν h, Born.realization (A w) (B w) (C w) (q h w))
    (p : List Bool → ℝ) (cal : ∀ h, 0 ≤ p h ∧ p h ≤ (∫ w, q h w ∂ν h) + 1/60) :
    Shots.reject p 400 [] 0 ≤ 1/1000000 := by
  refine replicated_test Born.H μ A B C hp ht pair triple ν prob ac q hi ?_ p cal
  exact fun h => (obs h).mono fun _ hw => from_projectors hw

#print axioms from_projectors
#print axioms calibrated_test
end GaussianNoise.Lab

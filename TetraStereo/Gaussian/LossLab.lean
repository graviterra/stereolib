import TetraStereo.Gaussian.LossShots
import TetraStereo.Gaussian.Born
import TetraStereo.Gaussian.TensorWindow

/-! From the unselected rank equality and a realization of the nine lossy
rates to a fixed-sample test. The efficiencies may vary with the draw and
the past, but they are shared down each column. -/
noncomputable section
open MeasureTheory
namespace GaussianNoise.Loss
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def realization (A B C : Submodule ℂ V) (p : ℝ) : Prop :=
  ∃ (e f x y z : V) (T U D : V →ₗ[ℂ] V) (i j k : ℝ),
    A ⊔ B ≤ Submodule.span ℂ ({e,f} : Set V) ∧
    (∀ a b : ℂ, ‖a • e + b • f‖^2 = ‖a‖^2 + ‖b‖^2) ∧
    x ∈ A ∧ y ∈ B ∧ z ∈ C ∧ ‖x‖^2 = 1 ∧ ‖y‖^2 = 1 ∧ ‖z‖^2 = 1 ∧
    Born.trace (T e) (T f) ≤ 1 ∧ Born.trace (U e) (U f) ≤ 1 ∧ Born.trace (D e) (D f) ≤ 1 ∧
    i ∈ Set.Icc (0 : ℝ) 1 ∧ j ∈ Set.Icc (0 : ℝ) 1 ∧ k ∈ Set.Icc (0 : ℝ) 1 ∧
    p = (6 + i * (‖T x‖^2 - ‖U x‖^2 - ‖D x‖^2) + j * (‖U y‖^2 - ‖D y‖^2 - ‖T y‖^2)
      + k * (‖D z‖^2 - ‖T z‖^2 - ‖U z‖^2)) / 9

theorem restrict_plane {A B C : Submodule ℂ V} {p : ℝ}
    (hr : realization A B C p) (inc : C ≤ A ⊔ B) : plane Born.H p := by
  obtain ⟨e,f,x,y,z,T,U,D,i,j,k,span,frame,hx,hy,hz,nx,ny,nz,ht,hu,hd,hi,hj,hk,rfl⟩ := hr
  obtain ⟨a,ha,px⟩ := Born.project (span ((le_sup_left : A ≤ A ⊔ B) hx)) nx frame
  obtain ⟨b,hb,py⟩ := Born.project (span ((le_sup_right : B ≤ A ⊔ B) hy)) ny frame
  obtain ⟨c,hc,pz⟩ := Born.project (span (inc hz)) nz frame
  refine ⟨a,b,c,_,_,_,_,_,_,i,j,k,ha,hb,hc,Born.signal_le _ _,ht,
    Born.signal_le _ _,hu,Born.signal_le _ _,hd,hi,hj,hk,?_⟩
  simp only [px, py, pz, score, column]

open TensorWindow
variable {Ω : Type*} [MeasurableSpace Ω] [FiniteDimensional ℂ V]

theorem replicated_test (μ : Measure Ω) (A B C : Ω → Submodule ℂ V)
    (hp : Integrable (fun w => rank (A w ⊔ B w)) μ)
    (ht : Integrable (fun w => rank (A w ⊔ B w ⊔ C w)) μ)
    (eq : (∫ w, rank (A w ⊔ B w) ∂μ) = ∫ w, rank (A w ⊔ B w ⊔ C w) ∂μ)
    (ν : List Bool → Measure Ω) (prob : ∀ h, IsProbabilityMeasure (ν h))
    (ac : ∀ h, ν h ≪ μ)
    (q : List Bool → Ω → ℝ) (hi : ∀ h, Integrable (q h) (ν h))
    (bridge : ∀ h, ∀ᵐ w ∂ν h, realization (A w) (B w) (C w) (q h w))
    (p : List Bool → ℝ) (cal : ∀ h, 0 ≤ p h ∧ p h ≤ (∫ w, q h w ∂ν h) + 1/60) :
    reject p 1500 [] 0 ≤ 1/1000000 := by
  have inc := containment A B C hp ht eq rfl
  refine false_rejection p fun h => ⟨(cal h).1, (cal h).2.trans ?_⟩
  haveI := prob h
  have hq : q h ≤ᵐ[ν h] fun _ => (8/9:ℝ) := by
    filter_upwards [(ac h).ae_le inc, bridge h] with w hw hb
    exact ceiling (restrict_plane hb hw)
  have hmean := integral_mono_ae (hi h) (integrable_const _) hq
  rw [integral_const, probReal_univ, one_smul] at hmean
  exact add_le_add_left hmean _

#print axioms restrict_plane
#print axioms replicated_test
end GaussianNoise.Loss

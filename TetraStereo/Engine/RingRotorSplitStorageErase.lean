import TetraStereo.Engine.RingRotorSplitStorageMixture

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} (S : Schedule ι) (E : Finset ℕ)

/-- Project the true prethermostat launch and independent Gaussian substitutions
through exactly the same coordinate filter as the exact-record experiment. -/
def statistic (x : Phase ι × Kicks ι) (i : {i // S.visible i}) :=
  residue S x.1 E x.2 i

def reference (π : Measure (Phase ι)) :=
  (π.prod (white (ι × ℕ))).map (statistic S E)

def offset (i : {i // S.visible i}) := ∑ j ∈ E, term S j 0 i

lemma base_kept (x : Phase ι × Kicks ι) :
    S.kept (base S E x) = statistic S E x - offset S E := by
  funext i
  exact congrFun (mid_level S (adjust S E (residue S x.1 E x.2))) i

theorem transfer_class [Finite ι] (hm : S.Regular) (π ρ : Measure (Phase ι))
    [SFinite π] [SFinite ρ] :
    (synthetic S E π ≪ synthetic S E ρ ↔ reference S E π ≪ reference S E ρ) ∧
    (synthetic S E π ⟂ₘ synthetic S E ρ ↔ reference S E π ⟂ₘ reference S E ρ) := by
  let V := fun z : Visible S => S.source (z - offset S E)
  have hv : Measurable V := (S.measurable_source hm).comp (by fun_prop)
  let G := fun x : Visible S × Kicks ι => observe S (V x.1) E x.2
  have ht : Measurable (statistic S E) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i.1).comp (residue_meas S E hm)
  obtain ⟨D,hD,hd⟩ := read_visible S E hm
  refine ReadLaw.populations (π.prod (white (ι × ℕ))) (ρ.prod (white (ι × ℕ)))
    (τ := white (ι × ℕ)) (G := G) (D := fun q => D q + offset S E)
    (model_meas S E hm) ht ((observe_meas S E hm).comp (hv.prodMap measurable_id))
    (by fun_prop) ?_ ?_
  · intro x
    have h : S.kept (base S E x) = S.kept (V (statistic S E x)) :=
      (base_kept S E x).trans (S.kept_source _).symm
    exact ⟨same_ac S _ E hm _ h,same_ac S _ E hm _ h.symm⟩
  · filter_upwards [hd] with w hw
    intro z
    unfold G V
    rw [hw,S.kept_source,sub_add_cancel]

/-- Erase any finite deterministic set of frames. No injectivity, continuity
or non-resonance of the forces is needed. The populations may be singular. -/
theorem erasures [Finite ι] (hm : S.Regular) (ha : ∀ n, S.a n ≠ 0)
    (π ρ : Measure (Phase ι)) [SFinite π] [SFinite ρ] :
    (missing S E π ≪ missing S E ρ ↔ reference S E π ≪ reference S E ρ) ∧
    (missing S E π ⟂ₘ missing S E ρ ↔ reference S E π ⟂ₘ reference S E ρ) := by
  obtain ⟨hp,hq⟩ := substitute S E hm ha π
  obtain ⟨hr,hs⟩ := substitute S E hm ha ρ
  obtain ⟨h₁,h₂⟩ := transfer_class S E hm π ρ
  rw [← h₁,← h₂]
  exact ⟨⟨fun h => hq.trans (h.trans hr),fun h => hp.trans (h.trans hs)⟩,
    ⟨fun h => h.mono_ac hq hs,fun h => h.mono_ac hp hr⟩⟩

assert_kernel_only transfer_class
assert_kernel_only erasures
end TetraStereo.Engine.RingSaddle.Split.Storage

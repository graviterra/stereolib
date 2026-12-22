import TetraStereo.Engine.RingRotorSplitStorageLip

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} [Fintype ι] {K L : NNReal} (S : Schedule ι) (n : ℕ)

theorem common (hm : S.Regular) (ha : ∀ n, S.a n ≠ 0)
    (hl : LipschitzWith K (frame S n)) (hb : AntilipschitzWith L (frame S n))
    (ho : Function.Surjective (frame S n)) (π : Measure (Phase ι)) [IsProbabilityMeasure π] :
    Class (reference S {n} π) (volume.map (project S n)) := by
  have ht : Measurable (statistic S {n}) := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i.1).comp (residue_meas S {n} hm)
  let F := fun w : Kicks ι => statistic S {n} (0,w)
  have hF : Measurable F := ht.comp (measurable_const.prodMk measurable_id)
  have h₀ : Class ((white (ι × ℕ)).map F) (volume.map (project S n)) :=
    row_class S n 0 ha hl hb ho
  have he := Class.mix π (white (ι × ℕ)) ht (hF.comp measurable_snd)
    (fun u => (row_class S n u ha hl hb ho).via h₀.swap)
  rw [← Measure.map_map hF measurable_snd,measurePreserving_snd.map_eq] at he
  exact he.via h₀

/-- One missing frame with a bi-Lipschitz onto force map removes all singular
distinctions, for arbitrary probability distributions of independent launches. -/
theorem one_frame (hm : S.Regular) (ha : ∀ n, S.a n ≠ 0)
    (hl : LipschitzWith K (frame S n)) (hb : AntilipschitzWith L (frame S n))
    (ho : Function.Surjective (frame S n))
    (π ρ : Measure (Phase ι)) [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] :
    Class (missing S {n} π) (missing S {n} ρ) := by
  have h := (common S n hm ha hl hb ho π).via (common S n hm ha hl hb ho ρ).swap
  exact ⟨(erasures S {n} hm ha π ρ).1.mpr h.1,(erasures S {n} hm ha ρ π).1.mpr h.2⟩

def keep (I : Set ℕ) (q : Record ι) (i : I) := q i

/-- The further retained set may be finite or infinite, for instance a stride. -/
theorem subset (hm : S.Regular) (ha : ∀ n, S.a n ≠ 0)
    (hl : LipschitzWith K (frame S n)) (hb : AntilipschitzWith L (frame S n))
    (ho : Function.Surjective (frame S n)) (I : Set ℕ) (hn : n ∉ I)
    (π ρ : Measure (Phase ι)) [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] :
    Class ((S.population π).map (keep I)) ((S.population ρ).map (keep I)) := by
  have hk : Measurable (keep (ι := ι) I) := by unfold keep; fun_prop
  have he : keep (ι := ι) I ∘ erase {n} = keep I := by
    funext q i
    have h : i.val ≠ n := fun hh => hn (hh ▸ i.property)
    simp [keep,erase,h]
  have h := (one_frame S n hm ha hl hb ho π ρ).push hk
  unfold missing at h
  rw [Measure.map_map hk (erase_meas _),Measure.map_map hk (erase_meas _),he] at h
  exact h

assert_kernel_only one_frame
assert_kernel_only subset
end TetraStereo.Engine.RingSaddle.Split.Storage

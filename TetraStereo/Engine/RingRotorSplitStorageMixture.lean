import TetraStereo.Engine.RingRotorSplitStorageKernel

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} (S : Schedule ι) (E : Finset ℕ)

def base (x : Phase ι × Kicks ι) := level S (adjust S E (residue S x.1 E x.2))

def model (x : (Phase ι × Kicks ι) × Kicks ι) := observe S (base S E x.1) E x.2

def missing (π : Measure (Phase ι)) := (S.population π).map (erase E)

def synthetic (π : Measure (Phase ι)) :=
  ((π.prod (white (ι × ℕ))).prod (white (ι × ℕ))).map (model S E)

lemma erase_meas : Measurable (erase (ι := ι) E) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold erase
  split <;> fun_prop

lemma residue_meas (hm : S.Regular) :
    Measurable (fun x : Phase ι × Kicks ι => residue S x.1 E x.2) := by
  have h := hm.1 0
  have hg (n : ℕ) : Measurable (fun w : Kicks ι => term S n (unpack w n)) := by
    have h₁ := hm.1 (n+1)
    have h₂ := hm.2 n
    unfold term frame unpack
    fun_prop
  refine measurable_pi_lambda _ fun i => ?_
  unfold residue mid Schedule.speed
  exact Measurable.add (by fun_prop) (Finset.measurable_sum E (fun j _ =>
    (measurable_pi_apply i).comp ((hg j).comp measurable_snd)))

lemma base_meas (hm : S.Regular) : Measurable (base S E) := by
  have hr := residue_meas S E hm
  have h := hm.1 0
  unfold base level adjust
  fun_prop

lemma model_meas (hm : S.Regular) : Measurable (model S E) :=
  (observe_meas S E hm).comp ((base_meas S E hm).prodMap measurable_id)

theorem replace_prefix [Finite ι] (hm : S.Regular) (π : Measure (Phase ι)) [SFinite π] :
    Class (missing S E π)
      ((π.prod (white (ι × ℕ))).map
        (fun x => erase E (trace S x.1 (cut E) x.2))) := by
  rw [missing,Schedule.population,Measure.map_map (erase_meas E) (S.measurable_traces hm)]
  refine Class.mix _ _ ((erase_meas E).comp (S.measurable_traces hm))
    ((erase_meas E).comp (trace_meas S hm (cut E))) ?_
  intro u
  have hF : Measurable (fun w => erase E (trace S u (cut E) w)) :=
    (erase_meas E).comp ((trace_meas S hm _).comp (measurable_const.prodMk measurable_id))
  have he := (pack_class S u hm (cut E)).push hF
  rw [Measure.map_map hF (pack_meas S u hm (cut E))] at he
  simp only [Function.comp_def, trace_pack] at he
  exact he

theorem substitute [Finite ι] (hm : S.Regular) (ha : ∀ n, S.a n ≠ 0)
    (π : Measure (Phase ι)) [SFinite π] :
    Class (missing S E π) (synthetic S E π) := by
  have hp : Measurable (patched (ι := ι) E) := refresh_meas _
  have he := Measure.map_prod_map π ((white (ι × ℕ)).prod (white (ι × ℕ))) measurable_id hp
  rw [Measure.map_id,show ((white (ι × ℕ)).prod (white (ι × ℕ))).map (patched E)
    = white (ι × ℕ) from redraw (fun t : ι × ℕ => t.2 ∈ E)] at he
  let F := fun x : Phase ι × Kicks ι => erase E (trace S x.1 (cut E) x.2)
  have hF : Measurable F := (erase_meas E).comp (trace_meas S hm (cut E))
  have h : (π.prod (white (ι × ℕ))).map F = synthetic S E π := by
    rw [he,← Measure.prodAssoc_prod,
      Measure.map_map hF (measurable_id.prodMap hp),
      Measure.map_map (hF.comp (measurable_id.prodMap hp)) MeasurableEquiv.prodAssoc.measurable]
    exact congrArg (Measure.map · ((π.prod (white (ι × ℕ))).prod (white (ι × ℕ))))
      (funext fun x => patched_fill S x.1.1 ha E x.1.2 x.2)
  rw [← h]
  exact replace_prefix S E hm π

assert_kernel_only replace_prefix
assert_kernel_only substitute
end TetraStereo.Engine.RingSaddle.Split.Storage

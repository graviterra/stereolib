import TetraStereo.Engine.RingRotorSplitStorageErrors

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} [Fintype ι]

theorem white_volume : Class (white ι) volume := by
  let f := fun x : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)
  have hp (x) : 0 < f x := Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero
  have hi : Integrable f volume :=
    Integrable.fintype_prod (f := fun _ : ι => gaussianPDFReal 0 1)
      (fun _ => integrable_gaussianPDFReal _ _)
  have he : white ι = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [white,Measure.infinitePi_eq_pi]
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun x => (hp x).le)]
    change ENNReal.ofReal (∫ x in Set.univ.pi s, f x ∂Measure.pi (fun _ : ι => (volume : Measure ℝ))) = _
    rw [Measure.restrict_pi_pi]
    unfold f
    rw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) (fun _ => gaussianPDFReal 0 1)]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg 0 1))]
    exact Finset.prod_congr rfl fun i _ =>
      (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm
  rw [he]
  exact ⟨withDensity_absolutelyContinuous _ _,withDensity_absolutelyContinuous'
    hi.aemeasurable.ennreal_ofReal (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')⟩

omit [Fintype ι] in
theorem white_row (n : ℕ) :
    (white (ι × ℕ)).map (fun w => unpack w n) = white ι := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  let j := fun i : ι => (i,n)
  have hj : Function.Injective j := fun _ _ h => congrArg Prod.fst h
  have hu : Measurable (fun w : Kicks ι => unpack w n) := by unfold unpack; fun_prop
  have he : (fun w : Kicks ι => unpack w n) ⁻¹' (Set.pi s t) =
      Set.pi (s.image j) (fun p => t p.1) := by
    ext w
    simp [Set.mem_pi,unpack,j]
  rw [Measure.map_apply hu (.pi s.countable_toSet fun i _ => ht i),he,
    Measure.infinitePi_pi _ (fun i _ => ht i.1),Finset.prod_image hj.injOn]

assert_kernel_only white_volume
assert_kernel_only white_row
end TetraStereo.Engine.RingSaddle.Split.Storage

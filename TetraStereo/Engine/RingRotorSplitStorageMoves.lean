import TetraStereo.Engine.RingRotorSplitStorageMove

/-! # Admissible transformations of prescribed positions and error coordinates -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*}

theorem adjust_rows (s : Finset ℕ) (f : ℕ → (ι → ℝ) → (ι → ℝ))
    (h : ∀ j ∈ s, Admissible (white ι) univ (f j))
    {P : Kicks ι → Prop} (hp : ∀ᵐ x ∂white (ι × ℕ), P x) :
    ∀ᵐ x ∂white (ι × ℕ), ∃ y, P y ∧ (∀ j ∈ s, unpack y j = f j (unpack x j)) ∧
      ∀ j ∉ s, unpack x j = unpack y j := by
  have hh := transfer_many (white (ι × ℕ)) (white ι) (fun j w => unpack w j)
    putRow (fun j => by unfold unpack; fun_prop) put_meas
  refine (hh ?_ ?_ ?_ ?_ s (fun _ => univ) f h hp).mono (fun _ h => h (by simp))
  · intro n
    refine resample _ _ _ _ (white_row n) (by unfold unpack; fun_prop) (put_meas n) ?_
    have he : (fun x : Kicks ι × Kicks ι => putRow n (x.1,unpack x.2 n)) =
        refresh (fun j : ι × ℕ => j.2 ≠ n) := by
      funext x j
      rcases j with ⟨i,m⟩
      by_cases h : m = n <;> simp [putRow,refresh,unpack,h]
    rw [he]
    exact redraw _
  · intro n x u
    funext i
    simp [unpack,putRow]
  · intro n m h x u
    funext i
    simp [unpack,putRow,h]
  · intro n x u v
    funext i
    by_cases e : i.2 = n <;> simp [putRow,e]

lemma translated (d : ℝ) :
    Admissible unitLaw ((d+·) ⁻¹' Ioo (-(1/2):ℝ) (1/2)) (d+·) := by
  have hm : Measurable (d+·) := by fun_prop
  refine ⟨hm measurableSet_Ioo,hm,?_⟩
  intro P hP
  let I := Ioo (-(1/2):ℝ) (1/2)
  have hp : ∀ᵐ x ∂volume, x ∈ I → P x := (ae_restrict_iff' measurableSet_Ioo).mp hP
  have hh : (volume : Measure ℝ).map (d + ·) = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self _
  rw [← hh] at hp
  exact (ae_of_ae_map (p := fun x => x ∈ I → P x) hm.aemeasurable hp).filter_mono
    Measure.restrict_le_self.absolutelyContinuous.ae_le

theorem adjust_errors (s : Finset (ι × ℕ)) (d : Kicks ι)
    {P : Kicks ι → Prop} (hp : ∀ᵐ x ∂draws ι, P x) :
    ∀ᵐ x ∂draws ι, (∀ j ∈ s, d j + x j ∈ Ioo (-(1/2):ℝ) (1/2)) →
      ∃ y, P y ∧ (∀ j ∈ s, y j = d j + x j) ∧ ∀ j ∉ s, x j = y j := by
  classical
  let put := fun (j : ι × ℕ) (v : Kicks ι × ℝ) (i : ι × ℕ) =>
    if i ≠ j then v.1 i else v.2
  have hm (j) : Measurable (put j) := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold put
    split <;> fun_prop
  refine transfer_many (draws ι) unitLaw (fun j w => w j) put measurable_pi_apply hm
    ?_ ?_ ?_ ?_ s _ _ (fun j _ => translated (d j)) hp
  · intro j
    apply resample (draws ι) unitLaw (fun w => w j) _ (Measure.infinitePi_map_eval (fun _ => unitLaw) j)
      (measurable_pi_apply j) (hm j)
    have h' : (fun x : Kicks ι × Kicks ι => put j (x.1,x.2 j)) =
        refresh (fun i : ι × ℕ => i ≠ j) := by
      funext x i
      by_cases hi : i = j <;> simp [put,refresh,hi]
    rw [h']
    exact fresh _
  · intro j x z
    simp [put]
  · intro i j hij x z
    simp [put,hij]
  · intro j x z v
    funext i
    by_cases e : i = j <;> simp [put,e]

assert_kernel_only adjust_rows
assert_kernel_only adjust_errors

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage

import TetraStereo.Engine.RingRotorSplitBiasNewLPassage

/-! # Stopping the stream at the first exit leaves independent fair bits -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

theorem fresh_union (j : ℕ) (A : Set Outcome) {E : Set Bits} (hE : MeasurableSet E) :
    stream (⋃ k ∈ A, passage j k ∩ drop k.2 ⁻¹' E) = stepLaw j A * stream E := by
  have hd : A.PairwiseDisjoint (fun k => passage j k ∩ drop k.2 ⁻¹' E) := by
    intro k _ l _ h
    exact disjoint_left.mpr fun _ hk hl => h (passage_unique hk.1 hl.1)
  rw [measure_biUnion (Set.to_countable _) hd (fun k _ =>
    (passage_meas j k).inter ((drop_meas k.2) hE))]
  simp only [fresh j _ hE, ENNReal.tsum_mul_right]
  have h := tsum_measure_preimage_singleton (μ := stepLaw j) (f := id) (Set.to_countable A)
    (fun k _ => measurableSet_singleton k)
  rw [show (∑' k : A, stepLaw j {k.val}) = stepLaw j A from h]

theorem passage_ae (j : ℕ) : ∀ᵐ w ∂stream, ∃ k, w ∈ passage j k := by
  have h : stream (⋃ k, passage j k) = 1 := by
    simpa using fresh_union j univ MeasurableSet.univ
  filter_upwards [(mem_ae_iff_prob_eq_one (MeasurableSet.iUnion (passage_meas j))).mpr h]
  exact fun w hw => mem_iUnion.mp hw

open Classical in
def trial (j : ℕ) (w : Bits) : Outcome :=
  if h : ∃ k, w ∈ passage j k then h.choose else (false,0)

theorem trial_eq {j : ℕ} {w : Bits} {k : Outcome} (h : w ∈ passage j k) : trial j w = k := by
  have he : ∃ k, w ∈ passage j k := ⟨k,h⟩
  rw [trial, dif_pos he]
  exact passage_unique he.choose_spec h

@[fun_prop] theorem trial_meas (j : ℕ) : Measurable (trial j) := by
  apply measurable_to_countable'
  intro k
  have hs : MeasurableSet {w | ¬∃ k, w ∈ passage j k} :=
    by rw [show {w | ¬∃ k, w ∈ passage j k} = (⋃ k, passage j k)ᶜ by ext; simp]; exact (MeasurableSet.iUnion (passage_meas j)).compl
  have he : trial j ⁻¹' {k} = passage j k ∪
      ({w | ¬∃ k, w ∈ passage j k} ∩ { _w : Bits | (false,0) = k }) := by
    ext w
    simp only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,mem_setOf_eq]
    by_cases h : ∃ k, w ∈ passage j k
    · rw [trial_eq h.choose_spec]
      exact ⟨fun h' => Or.inl (h' ▸ h.choose_spec), fun h' =>
        passage_unique h.choose_spec (h'.resolve_right fun x => x.1 h)⟩
    have hn : w ∉ passage j k := fun he => h ⟨_,he⟩
    simp [trial,h,hn]
  rw [he]
  exact (passage_meas j k).union (hs.inter (MeasurableSet.const _))

def splitAtExit (j : ℕ) (w : Bits) := (trial j w,drop (trial j w).2 w)

theorem split_exit (j : ℕ) :
    MeasurePreserving (splitAtExit j) stream ((stepLaw j).prod stream) := by
  have hd : Measurable (fun p : Outcome × Bits => drop p.1.2 p.2) :=
    measurable_from_prod_countable_right fun k => drop_meas k.2
  have hm : Measurable (splitAtExit j) :=
    (trial_meas j).prodMk (hd.comp ((trial_meas j).prodMk measurable_id))
  refine ⟨hm, (Measure.prod_eq fun A E hA hE => ?_).symm⟩
  rw [Measure.map_apply hm (hA.prod hE),← fresh_union j A hE]
  apply measure_congr
  filter_upwards [passage_ae j] with w hw
  obtain ⟨k,hk⟩ := hw
  apply propext
  change w ∈ splitAtExit j ⁻¹' (A ×ˢ E) ↔ w ∈ ⋃ k ∈ A, passage j k ∩ drop k.2 ⁻¹' E
  simp only [mem_preimage, splitAtExit,mem_prod,trial_eq hk,mem_iUnion,mem_inter_iff]
  exact ⟨fun h => ⟨k,h.1,hk,h.2⟩,by
    rintro ⟨l,hl,hp,he⟩
    obtain rfl := passage_unique hk hp
    exact ⟨hl,he⟩⟩

assert_kernel_only fresh_union
assert_kernel_only passage_ae
assert_kernel_only split_exit
end TetraStereo.Engine.RingSaddle.Lattice.Walk

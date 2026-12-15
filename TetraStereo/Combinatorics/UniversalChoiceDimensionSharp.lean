import TetraStereo.Combinatorics.UniversalChoiceDimensionSharpWitness

/-!
# The infimum contact multiplier is eleven and is never valid

This is a local bound in the space of the twelve squared-distance
measurements. All constants above eleven work for sufficiently small
errors. At every positive error up to 1/100 an injective realization
exceeds eleven times that error by at least its square.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Dimension.Sharp

theorem upper {ε : ℝ} {p : Fin 6 → Space 3} (h : Recorded ε p) (small : ε ≤ 1/100) :
    |‖p 4 - p 5‖^2 - 2| ≤ (11 + 54*ε)*ε := by
  unfold Recorded at h
  let f := h.center
  obtain ⟨t,ht⟩ := f.toFrame.spans finrank_euclideanSpace_fin (by linarith) (p 4-p 0)
  have e := f.mass_bound ht
  have hm : mass t ≤ 1 + 9*ε := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1 - 9/2*ε)
    apply e.trans
    linarith only [h.oc.nonneg,mul_le_mul_of_nonneg_right small h.oc.nonneg]
  have k := f.contact_bound ht
  rw [sub_sub_sub_cancel_right] at k
  linarith only [k,mul_le_mul_of_nonneg_right hm h.oc.nonneg]

theorem uniform (K : ℝ) (hk : 11 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ p : Fin 6 → Space 3,
      Recorded ε p → |‖p 4 - p 5‖^2 - 2| ≤ K*ε := by
  refine ⟨min (1/100) ((K-11)/54),lt_min (by norm_num) (by linarith),?_⟩
  intro ε h s p hp
  obtain ⟨a,b⟩ := le_min_iff.mp s
  exact (upper hp a).trans (mul_le_mul_of_nonneg_right (by linarith only [b]) h)

def Valid (K : ℝ) := ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ p : Fin 6 → Space 3,
  Recorded ε p → Function.Injective p → |‖p 4 - p 5‖^2 - 2| ≤ K*ε

theorem valid_iff (K : ℝ) : Valid K ↔ 11 < K := by
  constructor
  · rintro ⟨δ,hδ,all⟩
    let ε := min δ (1/100)
    have h : 0 < ε := lt_min hδ (by norm_num)
    obtain ⟨p,hp,i,_,l⟩ := lower h (min_le_right _ _)
    have bound := (abs_le.mp (all ε h (min_le_left _ _) p hp i)).2
    exact lt_of_mul_lt_mul_right (by linarith only [bound,l,sq_pos_of_pos h] :
      11*ε < K*ε) h.le
  intro hk
  obtain ⟨δ,hδ,a⟩ := uniform K hk
  exact ⟨δ,hδ,fun ε he le p hp _ => a ε he.le le p hp⟩

theorem unattained : sInf {K | Valid K} = 11 ∧ ¬ Valid 11 := by
  have e : {K | Valid K} = Set.Ioi 11 := Set.ext valid_iff
  exact ⟨by rw [e,csInf_Ioi],by rw [valid_iff]; exact lt_irrefl _⟩

assert_kernel_only upper
assert_kernel_only uniform
assert_kernel_only valid_iff
assert_kernel_only unattained

end TetraStereo.Combinatorics.Universal.Choice.Dimension.Sharp

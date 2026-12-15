import TetraStereo.Combinatorics.UniversalFlipLiftCanonical
import TetraStereo.Combinatorics.UniversalFlipLiftMatch

/-!
# Lifting four labelled sites through the full squared-distance cone

Any continuous curve of feasible squared-distance tables lifts between
specified placements whose signed volumes have nonnegative product.
A single global sign on the matrix root handles the two orientations.
Either or both endpoints may be singular. The rank is free to change
throughout the motion. In particular the straight segment in squared
distances always lifts under the same endpoint sign condition.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Shape

open HexagonStrip HexagonCage
open scoped unitInterval

private def signOK (flip : Bool) (p : Fin 4 → V) : Prop :=
  if flip then volumeAt 0 p 1 2 3 ≤ 0 else 0 ≤ volumeAt 0 p 1 2 3

private noncomputable def signed (flip : Bool) (p : Fin 4 → V) :=
  if flip then -p else p

private theorem signed_dist (flip : Bool) (p : Fin 4 → V) (i j : Fin 4) :
    ‖signed flip p i - signed flip p j‖^2 = ‖p i - p j‖^2 := by
  cases flip
  · rfl
  change ‖-p i - -p j‖^2 = _
  rw [neg_sub_neg,norm_sub_rev]

private theorem signed_volume (p : Fin 4 → V) :
    volumeAt 0 (signed true p) 1 2 3 = -volumeAt 0 p 1 2 3 := by
  simp [signed,volumeAt,det]
  ring

private theorem signed_proper (flip : Bool) (p : Fin 4 → V) (h : signOK flip p) :
    Proper (signed flip (canonical (fun i j => ‖p i - p j‖^2))) p := by
  apply four_proper
  · intro i j
    rw [signed_dist]
    exact canonical_dist _ (fun a b => by rw [norm_sub_rev]) (by simp) (gramOf_psd p) i j
  cases flip
  · exact (canonical_volume p).trans (abs_of_nonneg h)
  rw [signed_volume,canonical_volume,abs_of_nonpos h,neg_neg]

theorem lift_path (p q : Fin 4 → V) (same : 0 ≤ volumeAt 0 p 1 2 3 * volumeAt 0 q 1 2 3)
    (s : I → Fin 4 → Fin 4 → ℝ) (cont : ∀ i j, Continuous fun t => s t i j)
    (symm : ∀ t i j, s t i j = s t j i) (zero : ∀ t i, s t i i = 0)
    (psd : ∀ t, (gramOf (s t)).PosSemidef)
    (start : s 0 = fun i j => ‖p i-p j‖^2)
    (finish : s 1 = fun i j => ‖q i-q j‖^2) :
    ∃ γ : Path p q, ∀ t i j, ‖γ t i - γ t j‖^2 = s t i j := by
  have choice : ∃ flip, signOK flip p ∧ signOK flip q := by
    rcases mul_nonneg_iff.mp same with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨flip,hp,hq⟩ := choice
  let z (t : I) := signed flip (canonical (s t))
  have c : ∀ i, Continuous (fun t => z t i) := by
    intro i
    cases flip
    · exact canonical_continuous s cont psd i
    · exact (canonical_continuous s cont psd i).neg
  have l : Proper (z 0) p := by unfold z; rw [start]; exact signed_proper _ _ hp
  have r : Proper (z 1) q := by unfold z; rw [finish]; exact signed_proper _ _ hq
  obtain ⟨γ,e⟩ := matchEnds p q z c l r
  refine ⟨γ,fun t i j => ?_⟩
  rw [e]
  unfold z
  rw [signed_dist]
  exact canonical_dist _ (symm t) (zero t) (psd t) i j

theorem lift_segment (p q : Fin 4 → V)
    (same : 0 ≤ volumeAt 0 p 1 2 3 * volumeAt 0 q 1 2 3) :
    ∃ γ : Path p q, ∀ t i j, ‖γ t i - γ t j‖^2 =
      (1-(t:ℝ))*‖p i-p j‖^2 + (t:ℝ)*‖q i-q j‖^2 := by
  let s (t : I) (i j : Fin 4) := (1-(t:ℝ))*‖p i-p j‖^2 + (t:ℝ)*‖q i-q j‖^2
  refine lift_path p q same s (fun i j => by unfold s; fun_prop) ?_
    (by simp [s]) ?_ (by ext; simp [s]) (by ext; simp [s])
  · intro t i j
    unfold s
    rw [norm_sub_rev (p i),norm_sub_rev (q i)]
  · intro t
    have gram : gramOf (s t) = (1-(t:ℝ)) • gramOf (fun i j => ‖p i-p j‖^2) +
        (t:ℝ) • gramOf (fun i j => ‖q i-q j‖^2) := by
      ext i j
      simp only [gramOf,Matrix.of_apply,s,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    rw [gram]
    exact ((gramOf_psd p).smul (sub_nonneg.mpr t.property.2)).add
      ((gramOf_psd q).smul t.property.1)

assert_kernel_only lift_path
assert_kernel_only lift_segment

end TetraStereo.Combinatorics.UniversalStereo.Shape

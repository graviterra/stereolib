import TetraStereo.Gaussian.ScalarCycleCuts
import TetraStereo.Gaussian.ScalarColumnScores
import TetraStereo.Gaussian.ScalarEquality

/-!
# Graviterra — the 1/m score bound is sharp for every positive integer m

The cyclic shift on m copies passes the column test at length m. On each
old domain the fixed-space experiment has error exactly the input rank
divided by m. The unit experiment excludes every longer length. The
underlying observations are the common Gaussian tests on the m copies.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration
variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
section
variable [Module ℚ (V (Copies n) u hu)]
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V (Copies n) u hu)}

def gain (P : Set (I → V (Copies n) u hu)) (i o : J → I) (k : K → I) :=
  |score (ranked (model (Copies n) u hu)) P i o k (shift u hu n) -
    score (ranked (model (Copies n) u hu)) P i o k (shear (Copies n) u hu)|

theorem upper (hp : (shared n u hu).has P) (i o : J → I) (k : K → I) :
    ((n : ℝ)+1) * gain n u hu P i o k ≤ rank (select i '' P) :=
  budget i o k (raw n u hu).inside (raw n u hu).linear (raw n u hu).closed
    (reference n u hu) (graph u hu n) (shift_keeps n u hu) (passes n u hu) hp

theorem diagonal_in (hp : (shared n u hu).has P) :
    diagonal P 0 ⊆ response P id id id (shift u hu n) := by
  rintro _ ⟨v,hv,rfl⟩
  have h := keep n u hu (fun _ => some 0) hp v hv
  exact ⟨_,⟨h,(res_zero _ _ _ _).mpr fun _ => (shift_broadcast u hu _ _).symm⟩,rfl⟩

theorem attained (hp : (shared n u hu).has P) :
    ((n : ℝ)+1) * gain n u hu P id id id = rank P := by
  have h := (raw n u hu).inside hp
  have e : select id '' P = P := image_id _
  apply le_antisymm ((upper n u hu hp id id id).trans_eq (congrArg _ e))
  have heq : score (ranked (model (Copies n) u hu)) P id id id (shear (Copies n) u hu) = 0 := by
    have hi (x) : action (Copies n) u hu 1 x = x := by rw [map_one]; rfl
    simpa only [Cubic.orbit,pow_zero,pow_one] using
      (experiment (Copies n) u hu).shear_score (inside_observed n u hu hp) hi
  have q : rank (diagonal P 0) ≤
      score (ranked (model (Copies n) u hu)) P id id id (shift u hu n) :=
    mono (ranks _) (image_has (act_has (broadcast_graph u hu 0)) h)
      (image_has (select_has _ id) (part_has (graph_residual id id (graph u hu n)) h))
      (diagonal_in n u hu hp)
  have mul := diagonal_rank h (fun a => keep n u hu a hp) 0
  simp only [Copies,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at mul
  rw [gain,heq,sub_zero]
  exact mul.symm.trans_le (mul_le_mul_of_nonneg_left (q.trans (le_abs_self _)) (by positivity))

theorem unit_gain :
    ((n : ℝ)+1) * gain n u hu (univ : Set (Unit → V (Copies n) u hu)) id id id = 1 := by
  rw [attained n u hu (shared n u hu).full]
  have h : rank (univ : Set (Unit → V (Copies n) u hu)) = (Fintype.card Unit : ℝ) :=
    (ranks _).whole
  simpa using h

theorem no_longer {m : ℕ} (hm : n < m) : ¬ Density (shared n u hu) (shift u hu n) m := by
  intro den
  let P : Set (Unit → V (Copies n) u hu) := univ
  have e : select id '' P = P := image_id _
  have h := budget id id id (raw n u hu).inside (raw n u hu).linear (raw n u hu).closed
    (reference n u hu) (graph u hu n) (shift_keeps n u hu) den ((shared n u hu).full (I := Unit))
  change ((m : ℝ)+1) * gain n u hu P id id id ≤ rank (select id '' P) at h
  rw [e,← attained n u hu (show (shared n u hu).has P from (shared n u hu).full)] at h
  have pos : 0 < gain n u hu P id id id := by
    have e' : ((n : ℝ)+1) * gain n u hu P id id id = 1 := unit_gain n u hu
    exact pos_of_mul_pos_right (e'.symm ▸ zero_lt_one) (by positivity)
  exact h.not_gt (mul_lt_mul_of_pos_right (add_lt_add_left (Nat.cast_lt.mpr hm) _) pos)

end

theorem sharp :
    letI := scalars (Copies n) u hu
    Density (shared n u hu) (shift u hu n) n ∧
    ((n : ℝ)+1) * gain n u hu (univ : Set (Unit → V (Copies n) u hu)) id id id = 1 ∧
    ∀ m > n, ¬ Density (shared n u hu) (shift u hu n) m := by
  letI := scalars (Copies n) u hu
  exact ⟨passes n u hu,unit_gain n u hu,fun _ h => no_longer n u hu h⟩

#print axioms upper
#print axioms diagonal_in
#print axioms attained
#print axioms unit_gain
#print axioms no_longer
#print axioms sharp

end Graviterra.Gaussian.Cycle
end

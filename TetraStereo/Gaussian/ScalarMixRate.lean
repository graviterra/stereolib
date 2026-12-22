import TetraStereo.Gaussian.ScalarMixScores
import TetraStereo.Gaussian.ScalarColumnDiscount

/-!
# Graviterra — Gaussian examples with every rational prediction rate

For the hybrid on N copies with k identity components, each test of
real length q passes precisely for qk ≤ N. Ordinary input cost attains
the optimal factor k/N. No old complement is needed in these examples.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  (s : Finset (Copies n)) [Module ℚ (V (Copies n) u hu)]
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Set (I → V (Copies n) u hu)} (i o : J → I) (k : K → I)

local notation "W" => V (Copies n) u hu
local notation "T" => ranked (model (Copies n) u hu)
local notation "U₀" => shear (Copies n) u hu
local notation "X₀" => hybrid u hu s
local notation "𝟙" => AddMonoidHom.id W

theorem hybrid_discount :
    Discount (shared n u hu) X₀ U₀ (fraction s) := by
  refine ⟨fraction_nonneg _,?_⟩
  intro I J _ _ P hp i o
  have h := (raw n u hu).inside hp
  have f := select_has (ambient (model (Copies n) u hu)).alg i
  have b := (raw n u hu).inside (old_id n u hu)
  have hi : score T P i o i 𝟙 ≤ rank (select i '' P) :=
    mono (ranks _) (image_has f (part_has (graph_residual i o b) h))
      (image_has f h) (image_mono fun _ hv => hv.1)
  rw [hybrid_score n u hu s i o i hp]
  linarith only [mul_le_mul_of_nonneg_left hi (fraction_nonneg s)]

theorem best {a : ℝ} (acc : Accuracy (shared n u hu) X₀ U₀ a) :
    fraction s ≤ a := by
  have g := acc.2 ((shared n u hu).full (I := Unit)) id id id
  have e : select id '' (univ : Set (Unit → W)) = univ := image_id _
  have h : rank (univ : Set (Unit → W)) = (Fintype.card Unit : ℝ) := (ranks _).whole
  rw [fixed_unit,ref_score n u hu (shared n u hu).full,e,h,Fintype.card_unit,Nat.cast_one,
    mul_one,sub_zero,abs_of_nonneg (fraction_nonneg s)] at g
  exact g

theorem hybrid_rate : rate (shared n u hu) X₀ = fraction s :=
  le_antisymm (rate_le ((hybrid_discount n u hu s).controls (raw n u hu).inside (reference n u hu)))
    (best n u hu s (accuracy (raw n u hu).inside (raw n u hu).closed (raw n u hu).linear
      (reference n u hu) (hybrid_graph u hu s) (hybrid_keeps u hu n s)))

theorem hybrid_accuracy : Accuracy (shared n u hu) X₀ U₀ (fraction s) := by
  rw [← hybrid_rate n u hu s]
  exact accuracy (raw n u hu).inside (raw n u hu).closed (raw n u hu).linear (reference n u hu)
    (hybrid_graph u hu s) (hybrid_keeps u hu n s)

theorem threshold (m : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Fractional (shared n u hu) X₀ m t ↔ ((m:ℝ)+1+t) * s.card ≤ (n:ℝ)+1 := by
  rw [calibrate (D := shared n u hu) (raw n u hu).inside (raw n u hu).closed (raw n u hu).linear
    (reference n u hu) (hybrid_graph u hu s) (hybrid_keeps u hu n s) ht,
    hybrid_rate n u hu s,fraction,← mul_div_assoc]
  simp only [Copies,Fintype.card_fin,Nat.cast_succ,div_le_iff₀ (by positivity : 0 < (n:ℝ)+1),one_mul]

theorem integer_threshold (m : ℕ) :
    Density (shared n u hu) X₀ m ↔ (m+1) * s.card ≤ n+1 := by
  rw [integer_rate (D := shared n u hu) (raw n u hu).inside (raw n u hu).closed (raw n u hu).linear
    (reference n u hu) (hybrid_graph u hu s) (hybrid_keeps u hu n s),
    hybrid_rate n u hu s,fraction,← mul_div_assoc]
  simp only [Copies,Fintype.card_fin,Nat.cast_succ,div_le_iff₀ (by positivity : 0 < (n:ℝ)+1),one_mul]
  norm_cast

#print axioms hybrid_discount
#print axioms best
#print axioms hybrid_rate
#print axioms hybrid_accuracy
#print axioms threshold
#print axioms integer_threshold

end Graviterra.Gaussian.Cycle
end

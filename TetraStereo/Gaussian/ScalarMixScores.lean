import TetraStereo.Gaussian.ScalarMixAction
import TetraStereo.Gaussian.ScalarEquality

/-!
# Graviterra — every hybrid score is the corresponding average

The same mixing weight works before and after an arbitrary output
projection. The input and output arities may differ.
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

theorem old_id : (shared n u hu).has (ScalarTerms.graph 𝟙) := (shared n u hu).diag

theorem hybrid_kernel (hp : (shared n u hu).has P) :
    rank (part (residual i o X₀) P) = fraction s * rank (part (residual i o 𝟙) P) +
      (1-fraction s) * rank (part (residual i o U₀) P) :=
  rank_mix i o ((raw n u hu).inside hp) (fun e => keep n u hu e hp)
    (hybrid_graph u hu s) ((raw n u hu).inside (old_id n u hu))
    (reference n u hu).graph (first_split u hu s) (second_split u hu s)

theorem hybrid_score (hp : (shared n u hu).has P) :
    score T P i o k X₀ = fraction s * score T P i o k 𝟙 +
      (1-fraction s) * score T P i o k U₀ := by
  have hq : (shared n u hu).has (part (select k) P) :=
    (shared n u hu).cap hp (ScalarMatrixRules.map_preimage (select_has _ k) (bot_has _))
  have a := hybrid_kernel n u hu s i o hp
  have b := hybrid_kernel n u hu s i o hq
  have h := (raw n u hu).inside hp
  rw [projected i o k h (hybrid_graph u hu s),projected i o k h ((raw n u hu).inside (old_id n u hu)),
      projected i o k h (reference n u hu).graph,b] at a
  linarith only [a]

theorem ref_score (hp : (shared n u hu).has P) : score T P id id id U₀ = 0 := by
  have hi (x) : action (Copies n) u hu 1 x = x := by rw [map_one]; rfl
  simpa only [Cubic.orbit,pow_zero,pow_one] using
    (experiment (Copies n) u hu).shear_score (inside_observed n u hu hp) hi

theorem fixed_score (hp : (shared n u hu).has P) :
    score T P id id id X₀ = fraction s * rank P := by
  rw [hybrid_score n u hu s id id id hp,ref_score n u hu hp,mul_zero,add_zero,
    score,id_response _ (fun _ => rfl)]
  rfl

theorem fixed_unit :
    score T (univ : Set (Unit → W)) id id id X₀ = fraction s := by
  have h : rank (univ : Set (Unit → W)) = (Fintype.card Unit : ℝ) := (ranks _).whole
  rw [fixed_score n u hu s (shared n u hu).full,h,Fintype.card_unit,Nat.cast_one,mul_one]

#print axioms hybrid_kernel
#print axioms hybrid_score
#print axioms fixed_score
#print axioms fixed_unit

end Graviterra.Gaussian.Cycle
end

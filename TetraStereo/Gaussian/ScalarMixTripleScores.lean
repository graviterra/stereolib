import TetraStereo.Gaussian.ScalarMixTripleAction
import TetraStereo.Gaussian.ScalarMixScores
import TetraStereo.Gaussian.ScalarColumnMixture

/-!
# Graviterra — the two-atom formula on the concrete Gaussian diagram

The weights of the two visible components are the fractions assigned
to identity and multiplication by two. The remaining copies use the
original shear. Only the tests shared across copies are given.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

variable (n : ℕ) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  (s t : Finset (Copies n)) [Module ℚ (V (Copies n) u hu)]
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Set (I → V (Copies n) u hu)} (i o : J → I) (k : K → I)

local notation "W" => V (Copies n) u hu
local notation "T" => ranked (model (Copies n) u hu)
local notation "U₀" => shear (Copies n) u hu
local notation "X₀" => tripleAction u hu s t
local notation "𝟙" => AddMonoidHom.id W

local notation "D" => shared n u hu
local notation "𝟚" => twice W
variable (dis : Disjoint s t)

theorem twice_keep : Preserves D 𝟚 := by
  intro J _ P hp v hv
  have a := (raw n u hu).inside hp
  have b := (ambient _).diff a hv ((ambient _).diff a ((ambient _).zero a) hv)
  rw [zero_sub,sub_neg_eq_add] at b
  exact b

theorem triple_keep : Preserves D X₀ :=
  triple_keeps u hu s t (raw n u hu).inside (hybrid_keeps u hu n _) (keep n u hu _)

include dis
theorem triple_kernel (hp : (D).has P) :
    rank (part (residual i o X₀) P) = fraction s * rank (part (residual i o 𝟙) P) +
      fraction t * rank (part (residual i o 𝟚) P) +
      (1-fraction s-fraction t) * rank (part (residual i o U₀) P) :=
  rank_three i o ((raw n u hu).inside hp) (fun e => keep n u hu e hp)
    (triple_graph u hu s t) ((raw n u hu).inside (old_id n u hu))
    ((raw n u hu).inside (twice_old (raw n u hu).linear))
    (reference n u hu).graph (triple_first u hu s t dis) (triple_second u hu s t)
    (triple_rest u hu s t) dis (triple_commutes u hu s t)

theorem triple_score (hp : (D).has P) :
    score T P i o k X₀ = fraction s * score T P i o k 𝟙 +
      fraction t * score T P i o k 𝟚 +
      (1-fraction s-fraction t) * score T P i o k U₀ := by
  have hq : (D).has (part (select k) P) :=
    (D).cap hp (ScalarMatrixRules.map_preimage (select_has _ k) (bot_has _))
  have a := triple_kernel n u hu s t i o dis hp
  have b := triple_kernel n u hu s t i o dis hq
  have h := (raw n u hu).inside hp
  rw [projected i o k h (triple_graph u hu s t),projected i o k h ((raw n u hu).inside (old_id n u hu)),
      projected i o k h ((raw n u hu).inside (twice_old (raw n u hu).linear)),
      projected i o k h (reference n u hu).graph,b] at a
  linarith only [a]

theorem concrete : Mixture D 𝟙 𝟚 U₀ X₀ (fraction s) (fraction t) := by
  have sep (x : W) (h : AddMonoidHom.id W x = twice W x) : x = 0 := by
    have e : x+0 = x+x := (add_zero _).trans h
    exact (add_left_cancel e).symm
  refine ⟨old_id n u hu,twice_old (raw n u hu).linear,sep,
    fun _ _ hv => hv,twice_keep n u hu,reference n u hu,triple_graph u hu s t,
    fraction_nonneg _,fraction_nonneg _,?_,?_⟩
  · rw [← remaining dis]; exact fraction_nonneg _
  exact fun hp => triple_kernel n u hu s t prev next dis hp

theorem formula (m : ℕ) :
    potential D X₀ m =
      max (((m:ℝ)+1)*fraction s-1) 0 + max (((m:ℝ)+1)*fraction t-1) 0 :=
  (concrete n u hu s t dis).formula (raw n u hu).inside (raw n u hu).closed (raw n u hu).linear m

theorem unit_probe :
    score T (univ : Set (Unit → W)) id id id X₀ = fraction s := by
  have f (x : W) (h : x = twice W x) : x = 0 :=
    (concrete n u hu s t dis).apart x h
  have h : rank (univ : Set (Unit → W)) = (Fintype.card Unit : ℝ) := (ranks _).whole
  rw [triple_score n u hu s t id id id dis (D).full,ref_score n u hu (D).full]
  have e : score T (univ : Set (Unit → W)) id id id 𝟚 = 0 := by
    rw [score,zero_response _ (mem_univ _) f]
    exact (ranks _).empty
  rw [e,score,id_response _ (fun _ => rfl)]
  change fraction s * rank (univ : Set (Unit → W)) + _ + _ = _
  simp only [h,Fintype.card_unit,Nat.cast_one,mul_one,mul_zero,add_zero]

#print axioms triple_keep
#print axioms triple_kernel
#print axioms triple_score
#print axioms concrete
#print axioms formula
#print axioms unit_probe

end Graviterra.Gaussian.Cycle
end

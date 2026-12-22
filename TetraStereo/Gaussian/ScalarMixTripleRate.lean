import TetraStereo.Gaussian.ScalarMixTripleScores
import TetraStereo.Gaussian.ScalarColumnDiscount

/-!
# Graviterra — the largest visible weight is the prediction rate

Agreement with the two distinct integer actions gives disjoint spaces
modulo the zero class. The rank of their sum is at most the available
input rank modulo that class. A fixed-vector test attains the larger
weight when the identity is at least as frequent as doubling.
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

variable {R : Set (J ⊕ J → V (Copies n) u hu)} {Z : Set (J → V (Copies n) u hu)}

theorem pair_overlap (p : QuotientTest D R Z) :
    agreement R 𝟙 ∩ agreement R 𝟚 = Z := by
  have h := (raw n u hu).inside p.relation
  apply Subset.antisymm
  · intro v hv
    have g := (ambient _).diff h (mem_agreement.mp hv.2) (mem_agreement.mp hv.1)
    have out := p.vertical _ g (sub_self v)
    change v + v - v ∈ Z at out
    rwa [add_sub_cancel_right] at out
  exact subset_inter (p.inside (X := 𝟙) (fun _ _ hv => hv)) (p.inside (twice_keep n u hu))

theorem pair_capacity (p : QuotientTest D R Z) :
    rank (agreement R 𝟙) - rank Z + (rank (agreement R 𝟚) - rank Z) ≤
      rank (start R) - rank Z := by
  have h := (raw n u hu).inside p.relation
  have h1 := agreement_has h ((raw n u hu).inside (old_id n u hu))
  have h2 := agreement_has h ((raw n u hu).inside (twice_old (raw n u hu).linear))
  have hs := start_old h
  have m : rank (plus (agreement R 𝟙) (agreement R 𝟚)) + rank (agreement R 𝟙 ∩ agreement R 𝟚) =
      rank (agreement R 𝟙) + rank (agreement R 𝟚) := modular (ranks _) h1 h2
  rw [pair_overlap n u hu p] at m
  have e : rank (plus (agreement R 𝟙) (agreement R 𝟚)) ≤ rank (start R) := by
    apply mono (ranks _) (plus_has (ranks _) h1 h2) hs
    rintro _ ⟨a,ha,b,hb,rfl⟩
    simpa only [zero_sub,sub_neg_eq_add] using
      (ambient _).diff hs (agree_in ha) ((ambient _).diff hs ((ambient _).zero hs) (agree_in hb))
  linarith only [m,e]

include dis
theorem triple_controls (le : fraction t ≤ fraction s) : Controls D X₀ (fraction s) := by
  refine ⟨fraction_nonneg s,?_⟩
  intro J _ R Z p
  have g := triple_score n u hu s t Sum.inl Sum.inr Sum.inl dis p.relation
  change rank (agreement R X₀) = fraction s * rank (agreement R 𝟙) +
    fraction t * rank (agreement R 𝟚) + (1-fraction s-fraction t) * rank (agreement R U₀) at g
  rw [p.reference (raw n u hu).inside (reference n u hu)] at g
  have h : rank Z ≤ rank (agreement R 𝟚) := mono (ranks _) ((raw n u hu).inside p.zero)
    (agreement_has ((raw n u hu).inside p.relation)
      ((raw n u hu).inside (twice_old (raw n u hu).linear))) (p.inside (twice_keep n u hu))
  have a := mul_le_mul_of_nonneg_left (pair_capacity n u hu p) (fraction_nonneg s)
  have b := mul_le_mul_of_nonneg_right le (sub_nonneg.mpr h)
  linarith only [a,b,g]

theorem triple_best {a : ℝ} (acc : Accuracy D X₀ U₀ a) : fraction s ≤ a := by
  have g := acc.2 ((D).full (I := Unit)) id id id
  have e : select id '' (univ : Set (Unit → W)) = univ := image_id _
  have h : rank (univ : Set (Unit → W)) = (Fintype.card Unit : ℝ) := (ranks _).whole
  rw [unit_probe n u hu s t dis,ref_score n u hu (D).full,e,h,Fintype.card_unit,Nat.cast_one,
    mul_one,sub_zero,abs_of_nonneg (fraction_nonneg s)] at g
  exact g

theorem triple_rate (le : fraction t ≤ fraction s) : rate D X₀ = fraction s :=
  le_antisymm (rate_le (triple_controls n u hu s t dis le))
    (triple_best n u hu s t dis (accuracy (raw n u hu).inside (raw n u hu).closed
      (raw n u hu).linear (reference n u hu) (triple_graph u hu s t) (triple_keep n u hu s t)))

#print axioms pair_overlap
#print axioms pair_capacity
#print axioms triple_controls
#print axioms triple_best
#print axioms triple_rate

end Graviterra.Gaussian.Cycle
end

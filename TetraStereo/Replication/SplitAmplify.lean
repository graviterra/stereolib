import TetraStereo.Replication.SplitLift
import TetraStereo.Replication.SplitTable

/-!
# Arbitrarily large integer delay gaps from one priced violation

Only the edge weights, table and word need vary with the size of the
requested gap. The two finite index types are fixed throughout.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Some legal word beats every ordering by strictly more than L. -/
def Gap (I J : Type*) [Fintype I] [Fintype J] (L : ℕ) : Prop :=
  ∃ (G : Graph I) (g : I → J → ℝ) (w : J → ℕ),
    Legal G g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧
      ∀ f : I → ℕ, Function.Injective f → (∑ j, w j) + L < ∑ i, paths G f i

/-- One more rival and one more probe suffice for arbitrary prices. -/
theorem price_amplification (G : Graph I) (c : I → ℕ) (g : I → J → ℝ)
    (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ))
    (bad : ∀ f : I → ℕ, Function.Injective f →
      (∑ i, c i * hits g w i) < ∑ i, c i * paths G f i)
    (L : ℕ) : Gap (Option I) (Option J) L := by
  let S := ∑ i, c i * hits g w i
  let K := S + (∑ j, w j) + L + 2
  obtain ⟨u,v,hu,hv,len⟩ := sink_table G (fun i => K * c i) g hg w hw
  refine ⟨_,u,v,hu,hv,fun f hf => ?_⟩
  simp only [mul_assoc,← mul_sum] at len
  have ge : S+1 ≤ K := by unfold K; omega
  have le := price_floor G c K (S+1) ge bad f hf
  rw [Nat.mul_succ] at le
  change (∑ j, v j) = 1 + ∑ j, w j + K * S at len
  have : 1 + (∑ j, w j) + L < K := by unfold K; omega
  omega

/-- The extra source accounts for arbitrary integral demands.
Its price is one more than the hit cost of the hypothesized violation. -/
theorem demand_amplification (G : Graph I) (r c : I → ℕ) (g : I → J → ℝ)
    (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ))
    (bad : ∀ f : I → ℕ, Function.Injective f →
      (∑ i, c i * hits g w i) < ∑ i, c i * loaded G r f i)
    (L : ℕ) : Gap (Option (Option I)) (Option (Option J)) L := by
  let S := ∑ i, c i * hits g w i
  let T := S+1
  obtain ⟨u,v,hu,hv,one,old⟩ := source_table G r g hg w hw
  apply price_amplification (apex G r) (sourcePrice c T) u hu v hv _ L
  intro f hf
  apply lt_of_lt_of_le _ (demand_floor G r c T bad f hf)
  rw [Fintype.sum_option,one,mul_one]
  simp only [sourcePrice,old]
  exact Nat.add_lt_add_left (Nat.lt_succ_self S) _

#print axioms price_amplification
#print axioms demand_amplification
end Replication.GraphMargin

import TetraStereo.Combinatorics.FourFrontier

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

variable {n r k : ℕ} [NeZero n] {w v : ZMod n → Bool}

/-- The disagreement may be confined to any one of r disjoint classes,
    each preserved by changing the generator. -/
structure Mobile (r : ℕ) (w v : ZMod n → Bool) where
  color : ZMod n → Fin r
  stable : ∀ i (d : (ZMod n)ˣ), color (i*d.val) = color i
  avoid : ∀ j, ∃ d : (ZMod n)ˣ, ∀ i, color i ≠ j → w i = v (i*d.val)

def turn (u : ZMod n → Bool) (d : (ZMod n)ˣ) := fun i => u (i*d.val)

theorem Mobile.monomial (M : Mobile r w v) (xs : List (ZMod n)) (h : xs.length < r) :
    ∑ d : (ZMod n)ˣ, product xs (turn w d) =
    ∑ d : (ZMod n)ˣ, product xs (turn v d) := by
  have miss : ∃ j, j ∉ xs.map M.color := by
    by_contra! full
    have c := card_le_card (show univ ⊆ (xs.map M.color).toFinset from
      fun i _ => List.mem_toFinset.mpr (full i))
    rw [card_univ,Fintype.card_fin] at c
    have a := c.trans (xs.map M.color).toFinset_card_le
    rw [List.length_map] at a
    exact h.not_ge a
  obtain ⟨j,hj⟩ := miss
  obtain ⟨b,t⟩ := M.avoid j
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight b)]
  refine sum_congr rfl fun d _ => ?_
  unfold product
  congr 1
  apply List.map_congr_left
  intro i hi
  have a : M.color (i*d.val) ≠ j := by
    rw [M.stable]
    exact fun e => hj (List.mem_map.mpr ⟨i,hi,e⟩)
  simp only [turn,t _ a,Equiv.coe_mulRight,Units.val_mul,mul_assoc]

theorem Mobile.average (M : Mobile r w v) (l : k < r)
    {f : Scalar n} (hf : Expansion k f) :
    ∑ d : (ZMod n)ˣ, f (turn w d) = ∑ d : (ZMod n)ˣ, f (turn v d) := by
  induction hf with
  | term c xs h => rw [← mul_sum,← mul_sum,M.monomial xs (h.trans_lt l)]
  | add _ _ a b => simp only [sum_add_distrib,a,b]
  | sub _ _ a b => simp only [sum_sub_distrib,a,b]

/-- No color reversal or translation invariance needed here. -/
theorem Mobile.blind (M : Mobile r w v) (l : k < r) {f : Scalar n}
    (hf : Order raw k f) (s : ∀ d, ∀ x, f (turn x d) = f x) : f w = f v := by
  have a := M.average l (expand hf)
  simp only [s,sum_const,card_univ,nsmul_eq_mul] at a
  exact mul_left_cancel₀ (by positivity) a

theorem Mobile.records (M : Mobile r w v) (l : k < r) : record k w = record k v := by
  funext i
  exact M.blind l i.property.1 (fun d u => by
    rw [show turn u d = step 0 d u by funext j; simp [turn,step]]
    exact i.property.2.affine 0 d u)

assert_kernel_only Mobile.records

end Rise

end
end TetraStereo.Four

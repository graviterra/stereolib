import TetraStereo.Gaussian.ScalarRealEnvelope

/-!
# Graviterra — arbitrary widths at fractional lengths

Projection of a lane may increase the size of the terminal fibre
relative to its image. The sign of the discount makes this a valid
upper bound. No additional initial coordinates improve the per-input
optimum.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J] {t : ℝ} {P : Set (Index (n+1) J → Space S)}

theorem discounted (hp : (ambient S).alg.has P) :
    profit X t P = ((n:ℝ)+1+t)*rank (list X P) + (1-t)*rank (fibre P) - rank P := by
  have eq : rank P = rank (select prev '' P) + rank (fibre P) :=
    nullity (ranks S) (select_has (ambient S).alg prev) hp
  rw [profit,charge_eq t hp,eq]
  ring

theorem fibre_lane (j : J) (hp : (ambient S).alg.has P) :
    rank (fibre P) ≤ rank (fibre (select (lane j) '' P)) +
      rank (fibre (part (select (lane j)) P)) := by
  have f := select_has (ambient S).alg (lane (n := n+1) j)
  have a : select (lane j) '' fibre P ⊆ fibre (select (lane j) '' P) := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv.1,rfl⟩,funext fun p => congrFun hv.2 (p.1,j)⟩
  have b : part (select (lane j)) (fibre P) = fibre (part (select (lane j)) P) := by
    ext v
    exact and_right_comm
  have e : rank (fibre P) = rank (select (lane j) '' fibre P) +
      rank (part (select (lane j)) (fibre P)) := nullity (ranks S) f (fibre_has hp)
  rw [e,b]
  exact add_le_add (mono (ranks S) (image_has f (fibre_has hp)) (fibre_has (image_has f hp)) a) le_rfl

variable (hx : (ambient S).alg.has (ScalarTerms.graph X)) (ht : t ∈ Icc (0:ℝ) 1)
include hx ht

theorem lane_profit (hp : (ambient S).alg.has P) (j : J) :
    profit X t P ≤ profit X t (select (lane j) '' P) + profit X t (part (select (lane j)) P) := by
  have f := select_has (ambient S).alg (lane (n := n+1) j)
  have b : part (select (lane j)) (list X P) = list X (part (select (lane j)) P) := by
    ext v
    exact and_right_comm
  have c : rank (select (lane j) '' list X P) ≤ rank (list X (select (lane j) '' P)) :=
    mono (ranks S) (image_has f (labeled hx hp))
      (labeled hx (image_has f hp)) (lane_subset j)
  have d : rank (list X P) = rank (select (lane j) '' list X P) +
      rank (part (select (lane j)) (list X P)) := nullity (ranks S) f (labeled hx hp)
  have e : rank P = rank (select (lane j) '' P) + rank (part (select (lane j)) P) :=
    nullity (ranks S) f hp
  rw [discounted hp,discounted (image_has f hp),discounted (part_has f hp),d,b,e]
  linarith only [mul_le_mul_of_nonneg_left c (add_nonneg
    (show 0 ≤ (n:ℝ)+1 by positivity) ht.1),mul_le_mul_of_nonneg_left (fibre_lane j hp) (sub_nonneg.mpr ht.2)]

variable (hd : InAmbient (ambient S) D)
include hd

theorem width (a : ℝ)
    (upper : ∀ Q : Set (Index (n+1) Unit → Space S), D.has Q → profit X t Q ≤ a)
    (hp : D.has P) : profit X t P ≤ (Fintype.card J : ℝ) * a := by
  classical
  suffices ∀ s : Finset J, ∀ Q : Set (Index (n+1) J → Space S), D.has Q →
      (∀ v ∈ Q, ∀ j ∉ s, select (lane j) v = 0) → profit X t Q ≤ (s.card:ℝ)*a by
    exact this Finset.univ P hp (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Q hq zero
    have eq : Q = {0} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr ((ambient S).zero (hd hq)))
      intro v hv
      exact funext fun p => congrFun (zero v hv p.2 (by simp)) (p.1,())
    rw [eq,zero_test,Finset.card_empty,Nat.cast_zero,zero_mul]
  | @insert j s hj ih =>
    intro Q hq zero
    have f := select_has D (lane (n := n+1) j)
    have cut : D.has (part (select (lane j)) Q) :=
      D.cap hq (ScalarMatrixRules.map_preimage f (bot_has D))
    have b := ih _ cut (by
      intro v hv k hk
      by_cases e : k = j
      · subst k; exact hv.2
      exact zero v hv.1 k (by simp [e,hk]))
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (lane_profit hx ht (hd hq) j).trans (add_le_add (upper _ (ScalarMatrixRules.map_image f hq)) b)

variable (cl : ScalarGenerated.Closed (ambient S) D) (keep : Preserves D X)
include cl keep

theorem per_input (hp : D.has P) :
    profit X t P ≤ Fintype.card J * curve D X ((n:ℝ)+1+t) :=
  width hx ht hd _ (fun _ h => test_le hd cl hx keep ht h) hp

theorem threshold :
    Fractional D X n t ↔ curve D X ((n:ℝ)+1+t) = 0 := by
  refine ⟨fun h => le_antisymm ((upper_iff hd cl hx keep ht).mpr (fun _ hp => h hp))
    (curve_nonneg hd cl keep _),?_⟩
  intro e J _ P hp
  exact (per_input hx ht hd cl keep hp).trans_eq (by rw [e,mul_zero])

#print axioms discounted
#print axioms fibre_lane
#print axioms lane_profit
#print axioms width
#print axioms per_input
#print axioms threshold

end Graviterra.ScalarIteration.History
end

import TetraStereo.Gaussian.ScalarColumnPotential

/-!
# Graviterra — it suffices to test one initial vector

Peel off a coordinate at a time, projecting both the old relation
and its actual trajectories. The projected trajectories need only
be contained in the trajectories of the projection.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {n : ℕ} {P : Set (Index n J → Space S)}

def lane (j : J) : Index n Unit → Index n J := fun p => (p.1,j)

omit [Fintype J] in
theorem lane_subset (j : J) : select (lane j) '' list X P ⊆ list X (select (lane j) '' P) := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨⟨v,hv.1,rfl⟩,(res_zero _ _ _ _).mpr fun p => (res_zero _ _ _ _).mp hv.2 (p.1,j)⟩

theorem lane_gain (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : (ambient S).alg.has P) (j : J) :
    gain X P ≤ gain X (select (lane j) '' P) + gain X (part (select (lane j)) P) := by
  have f := select_has (ambient S).alg (lane (n := n) j)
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
  unfold gain
  rw [d,b,e,mul_add]
  linarith only [mul_le_mul_of_nonneg_left c (show 0 ≤ (n:ℝ)+1 by positivity)]

variable (hd : InAmbient (ambient S) D) (hx : (ambient S).alg.has (ScalarTerms.graph X))
include hd hx

theorem width (a : ℝ)
    (upper : ∀ Q : Set (Index n Unit → Space S), D.has Q → gain X Q ≤ a)
    (hp : D.has P) : gain X P ≤ (Fintype.card J : ℝ) * a := by
  classical
  suffices ∀ s : Finset J, ∀ Q : Set (Index n J → Space S), D.has Q →
      (∀ v ∈ Q, ∀ j ∉ s, select (lane j) v = 0) → gain X Q ≤ (s.card:ℝ)*a by
    exact this Finset.univ P hp (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Q hq zero
    have eq : Q = {0} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr ((ambient S).zero (hd hq)))
      intro v hv
      exact funext fun p => congrFun (zero v hv p.2 (by simp)) (p.1,())
    have e : list X Q = Q := by
      rw [eq]
      exact Subset.antisymm (fun _ h => h.1)
        (singleton_subset_iff.mpr ⟨rfl,(residual prev next X).map_zero⟩)
    have z : rank Q = 0 := by rw [eq]; exact (ranks S).empty
    rw [gain,e,z,mul_zero,sub_zero,Finset.card_empty,Nat.cast_zero,zero_mul]
  | @insert j s hj ih =>
    intro Q hq zero
    have f := select_has D (lane (n := n) j)
    have cut : D.has (part (select (lane j)) Q) :=
      D.cap hq (ScalarMatrixRules.map_preimage f (bot_has D))
    have b := ih _ cut (by
      intro v hv k hk
      by_cases e : k = j
      · subst k; exact hv.2
      exact zero v hv.1 k (by simp [e,hk]))
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (lane_gain hx (hd hq) j).trans (add_le_add (upper _ (ScalarMatrixRules.map_image f hq)) b)

variable [Module ℚ (Space S)] (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
include cl l

theorem gain_bound (hp : D.has P) : gain X P ≤ (Fintype.card J : ℝ) * potential D X n :=
  width hd hx _ (fun _ h => le_potential hd cl l hx h) hp

theorem passing : Density D X n ↔ potential D X n = 0 := by
  constructor
  · intro h
    obtain ⟨_,hp,e,_⟩ := maximizer hd cl l hx n
    exact le_antisymm (e.symm.trans_le (sub_nonpos.mpr (h hp))) (potential_nonneg hd cl l hx n)
  intro e J _ P hp
  apply sub_nonpos.mp
  exact (gain_bound hd hx cl l hp).trans_eq (by rw [e,mul_zero])

theorem single_test : Density D X n ↔
    ∀ Q : Set (Index n Unit → Space S), D.has Q → ((n:ℝ)+1) * rank (list X Q) ≤ rank Q := by
  refine ⟨fun h _ hp => h hp,?_⟩
  intro h
  apply (passing hd hx cl l).mpr
  obtain ⟨_,hp,e,_⟩ := maximizer hd cl l hx n
  exact le_antisymm (e.symm.trans_le (sub_nonpos.mpr (h _ hp))) (potential_nonneg hd cl l hx n)

#print axioms lane_gain
#print axioms width
#print axioms gain_bound
#print axioms passing
#print axioms single_test

end Graviterra.ScalarIteration
end

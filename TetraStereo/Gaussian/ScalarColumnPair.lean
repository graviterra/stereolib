import TetraStereo.Gaussian.ScalarColumnError

/-!
# Graviterra — joint column budgets for two separated actions

At length two, trajectories of two actions with injective difference
are disjoint. Each additional entry pays for at least one copy of
the generic trajectory rank. This holds on every old relation.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X Y U : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J]

theorem list_old (hg : D.has (ScalarTerms.graph X)) {P : Set (Index n J → Space S)}
    (hp : D.has P) : D.has (list X P) := by
  have e : list X P = P ∩ {v | ∀ p : Fin n × J, X (v (prev p)) = v (next p)} := by
    ext v
    exact and_congr_right fun _ => (res_zero _ _ _ _).trans (forall_congr' fun _ => eq_comm)
  rw [e]
  exact D.cap hp (D.all (fun p : Fin n × J => {v : Index n J → Space S |
    X (v (prev p)) = v (next p)}) fun p => D.pull
      (fun b : Bool => if b then next p else prev p) hg)

theorem rank_first (hx : (ambient S).alg.has (ScalarTerms.graph X))
    {P : Set (Index n J → Space S)} (hp : (ambient S).alg.has P) :
    rank (list X P) = rank (select first '' list X P) := by
  apply select_rank (ranks S) (labeled hx hp)
  intro v hv h
  rw [← as_column hv,h]
  funext p
  exact iterate_fixed X.map_zero _

theorem rank_full (hx : (ambient S).alg.has (ScalarTerms.graph X)) (n : ℕ) :
    rank (list X (univ : Set (Index n Unit → Space S))) = 1 := by
  have e : select first '' list X (univ : Set (Index n Unit → Space S)) = univ := by
    apply eq_univ_of_forall
    intro v
    exact ⟨column X v n,⟨mem_univ _,(res_zero _ _ _ _).mpr
      (fun p => iterate_succ_apply' X p.1.val _)⟩,rfl⟩
  rw [rank_first hx (ambient S).alg.full,e]
  have b : rank (univ : Set (Unit → Space S)) = (Fintype.card Unit : ℝ) := (ranks _).whole
  simpa only [Fintype.card_unit,Nat.cast_one] using b

variable (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (hy : (ambient S).alg.has (ScalarTerms.graph Y)) (sep : ∀ x, X x = Y x → x = 0)
include hx hy sep

theorem pair_base {P : Set (Index 1 J → Space S)} (hp : (ambient S).alg.has P) :
    rank (list X P) + rank (list Y P) ≤ rank P := by
  have a := labeled hx hp
  have b := labeled hy hp
  have e : list X P ∩ list Y P = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ((ambient S).zero ((ambient S).alg.cap a b)))
    intro v hv
    have h : select first v = 0 := by
      funext j
      exact sep _ (((res_zero _ _ _ _).mp hv.1.2 (0,j)).symm.trans
        ((res_zero _ _ _ _).mp hv.2.2 (0,j)))
    rw [mem_singleton_iff,← as_column hv.1,h]
    funext p
    exact iterate_fixed X.map_zero _
  have w : plus (list X P) (list Y P) ⊆ P := by
    rintro _ ⟨x,h,y,g,rfl⟩
    simpa only [zero_sub,sub_neg_eq_add] using
      (ambient S).diff hp h.1 ((ambient S).diff hp ((ambient S).zero hp) g.1)
  have m := modular (ranks S) a b
  rw [e,(ranks S).empty,add_zero] at m
  exact m.symm.trans_le (mono (ranks S) (plus_has (ranks S) a b) hp w)

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (hu : Admissible D U)
include hd cl hu

theorem pair_budget (n : ℕ) {P : Set (Index (n+1) J → Space S)} (hp : D.has P) :
    rank (list X P) + rank (list Y P) + (n : ℝ) * rank (list U P) ≤ rank P := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact pair_base hx hy sep (hd hp)
  | succ n ih =>
    have h := ih (ScalarMatrixRules.map_image (select_has D prev) hp)
    have a := prefix_rank hx (hd hp)
    have b := prefix_rank hy (hd hp)
    have c := mul_le_mul_of_nonneg_left (prefix_rank hu.graph (hd hp)) (Nat.cast_nonneg (α := ℝ) n)
    have d : rank (list U P) ≤ rank (fibre P) := vertical hd cl hu hp prev next
    have e : rank P = rank (select prev '' P) + rank (fibre P) :=
      nullity (ranks S) (select_has (ambient S).alg prev) (hd hp)
    rw [Nat.cast_succ,add_mul,one_mul,e,← add_assoc]
    exact add_le_add ((add_le_add (add_le_add a b) c).trans h) d

#print axioms list_old
#print axioms rank_full
#print axioms pair_base
#print axioms pair_budget

end Graviterra.ScalarIteration
end

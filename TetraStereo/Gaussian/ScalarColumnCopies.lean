import TetraStereo.Gaussian.ScalarColumnWidth

/-!
# Graviterra — exact amplification by independent copies

An old product of one-column maximizers attains the upper bound for
every width, even when other old predicates may couple all the lanes.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {n : ℕ} {Q : Set (Index n Unit → Space S)}

def copies (Q : Set (Index n Unit → Space S)) (s : Finset J) :=
  {v : Index n J → Space S | ∀ j : J, (j ∈ s → select (lane j) v ∈ Q) ∧
    (j ∉ s → select (lane j) v = 0)}

theorem copies_old (hq : D.has Q) (s : Finset J) : D.has (copies Q s) := by
  refine D.all (fun j : J => {v : Index n J → Space S |
    (j ∈ s → select (lane j) v ∈ Q) ∧ (j ∉ s → select (lane j) v = 0)}) ?_
  intro j
  by_cases h : j ∈ s
  · simp only [h,not_true_eq_false,forall_const,IsEmpty.forall_iff,and_true]
    exact D.pull (lane j) hq
  simp only [h,not_false_eq_true,forall_const,IsEmpty.forall_iff,true_and]
  exact D.pull (lane j) (bot_has D)

omit [Fintype J] in
theorem copies_image [DecidableEq J] (hq : (ambient S).alg.has Q) (s : Finset J) (j : J) :
    select (lane j) '' copies Q (insert j s) = Q := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr (fun _ hv => (hv j).1 (Finset.mem_insert_self _ _))
  intro v hv
  let w : Index n J → Space S := fun p => if p.2 = j then v (p.1,()) else 0
  have eq : select (lane j) w = v := by funext p; simp [w,select,lane]
  refine ⟨w,?_,eq⟩
  intro k
  by_cases h : k = j
  · subst k
    exact ⟨fun _ => by rw [eq]; exact hv,fun hn => (hn (Finset.mem_insert_self _ _)).elim⟩
  have e : select (lane k) w = 0 := by funext p; simp [w,select,lane,h]
  exact ⟨fun _ => by rw [e]; exact (ambient S).zero hq,fun _ => e⟩

omit [Fintype J] in
theorem copies_kernel [DecidableEq J] (hq : (ambient S).alg.has Q) {s : Finset J}
    {j : J} (hj : j ∉ s) : part (select (lane j)) (copies Q (insert j s)) = copies Q s := by
  ext v
  constructor
  · intro h k
    refine ⟨fun e => (h.1 k).1 (Finset.mem_insert_of_mem e),?_⟩
    intro hk
    by_cases e : k = j
    · subst k; exact h.2
    exact (h.1 k).2 (by simp [e,hk])
  intro h
  refine ⟨?_,(h j).2 hj⟩
  intro k
  refine ⟨?_,fun e => (h k).2 (fun a => e (Finset.mem_insert_of_mem a))⟩
  intro e
  rcases Finset.mem_insert.mp e with rfl|hks
  · rw [(h _).2 hj]; exact (ambient S).zero hq
  exact (h k).1 hks

theorem copies_rank (hq : (ambient S).alg.has Q) (s : Finset J) :
    rank (copies Q s) = (s.card : ℝ) * rank Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have eq : copies Q (∅ : Finset J) = {0} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr ((ambient S).zero (copies_old hq _)))
      intro v hv
      exact funext fun p => congrFun ((hv p.2).2 (by simp)) (p.1,())
    rw [eq,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact (ranks S).empty
  | @insert j s hj ih =>
    have eq : rank (copies Q (insert j s)) = rank (select (lane j) '' copies Q (insert j s)) +
        rank (part (select (lane j)) (copies Q (insert j s))) :=
      nullity (ranks S) (select_has (ambient S).alg _) (copies_old hq _)
    rw [eq,copies_image hq,copies_kernel hq hj,ih,Finset.card_insert_of_notMem hj,
      Nat.cast_succ,add_mul,one_mul,add_comm]

omit [Fintype J] in
theorem copies_list (s : Finset J) : list X (copies Q s) = copies (list X Q) s := by
  ext v
  constructor
  · intro h j
    exact ⟨fun e => ⟨(h.1 j).1 e,(res_zero _ _ _ _).mpr fun p =>
      (res_zero _ _ _ _).mp h.2 (p.1,j)⟩,(h.1 j).2⟩
  intro h
  refine ⟨fun j => ⟨fun e => ((h j).1 e).1,(h j).2⟩,(res_zero _ _ _ _).mpr ?_⟩
  intro p
  by_cases e : p.2 ∈ s
  · exact (res_zero _ _ _ _).mp ((h p.2).1 e).2 (p.1,())
  exact (congrFun ((h p.2).2 e) (p.1.succ,())).trans
    ((congrArg X (congrFun ((h p.2).2 e) (p.1.castSucc,()))).trans X.map_zero).symm

theorem sharp_width [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
    (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (J : Type) [Fintype J] (n : ℕ) :
    IsGreatest {a : ℝ | ∃ P : Set (Index n J → Space S), D.has P ∧ gain X P = a}
      ((Fintype.card J : ℝ) * potential D X n) := by
  obtain ⟨Q,hq,e,_⟩ := maximizer hd cl l hx n
  refine ⟨⟨_,copies_old hq Finset.univ,?_⟩,?_⟩
  · rw [← e,gain,gain,copies_list,copies_rank (labeled hx (hd hq)),copies_rank (hd hq),
      Finset.card_univ,mul_sub,mul_left_comm]
  rintro _ ⟨P,hp,rfl⟩
  exact gain_bound hd hx cl l hp

#print axioms copies_old
#print axioms copies_rank
#print axioms copies_list
#print axioms sharp_width

end Graviterra.ScalarIteration
end

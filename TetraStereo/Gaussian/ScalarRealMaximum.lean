import TetraStereo.Gaussian.ScalarRealWidth

/-!
# Graviterra — the greatest maximizing relation at a real length

The discount is a nonnegative reward for overlap with the zero-prefix
subspace. This gives the same invariant maximizer principle as for
ordinary columns. Independent copies attain the exact width bound.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J] {t : ℝ} {P : Set (Index (n+1) J → Space S)}

def targets (X : Space S →+ Space S) (n : ℕ) (J : Type) : Bool → Set (Index (n+1) J → Space S)
  | false => list X univ
  | true => fibre univ

def rewards (n : ℕ) (t : ℝ) : Bool → ℝ
  | false => (n:ℝ)+1+t
  | true => 1-t

theorem as_cost (hp : (ambient S).alg.has P) :
    -profit X t P = ColumnMinimum.value 1 (rewards n t) (targets X n J) P := by
  have a : P ∩ list X univ = list X P := by
    ext v
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_univ _,h.2⟩⟩
  have b : P ∩ fibre univ = fibre P := by
    ext v
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_univ _,h.2⟩⟩
  simp only [ColumnMinimum.value,Fintype.sum_bool,rewards,targets,a,b,discounted hp]
  ring

omit [Fintype J] in
theorem fibre_copies (s : Finset J) {Q : Set (Index (n+1) Unit → Space S)} :
    fibre (copies Q s) = copies (fibre Q) s := by
  ext v
  constructor
  · intro h j
    exact ⟨fun e => ⟨(h.1 j).1 e,funext fun p => congrFun h.2 (p.1,j)⟩,(h.1 j).2⟩
  intro h
  refine ⟨fun j => ⟨fun e => ((h j).1 e).1,(h j).2⟩,?_⟩
  funext p
  by_cases e : p.2 ∈ s
  · exact congrFun ((h p.2).1 e).2 (p.1,())
  exact congrFun ((h p.2).2 e) (p.1.castSucc,())

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  (ht : t ∈ Icc (0:ℝ) 1)
include hd cl l hx keep ht

theorem greatest (n : ℕ) (J : Type) [Fintype J] :
    ∃ P : Set (Index (n+1) J → Space S), D.has P ∧
      (∀ Q : Set (Index (n+1) J → Space S), D.has Q → profit X t Q ≤ profit X t P) ∧
      (∀ Q, D.has Q → profit X t P ≤ profit X t Q → Q ⊆ P) ∧
      ∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) → ∀ v ∈ P, T ∘ v ∈ P := by
  have a (i) : 0 ≤ rewards n t i := by
    cases i
    · exact add_nonneg (by positivity : 0 ≤ (n:ℝ)+1) ht.1
    exact sub_nonneg.mpr ht.2
  have b (i) : (ambient S).alg.has (targets X n J i) := by
    cases i
    · exact labeled hx (ambient S).alg.full
    exact fibre_has (ambient S).alg.full
  obtain ⟨P,hp,m,g,k⟩ := ColumnMinimum.weighted hd cl l 1 _ _ a b
  refine ⟨P,hp,?_,?_,?_⟩
  · intro Q hq
    rw [← neg_le_neg_iff,as_cost (hd hp),as_cost (hd hq)]
    exact m _ hq
  · intro Q hq e
    apply g _ hq
    rwa [← as_cost (hd hp),← as_cost (hd hq),neg_le_neg_iff]
  intro T h
  apply k _ h
  intro i v hv
  cases i
  · exact ColumnMinimum.list_stable (ColumnMinimum.commute keep h) hv
  refine ⟨mem_univ _,?_⟩
  funext p
  exact (congrArg T (congrFun hv.2 p)).trans T.map_zero

theorem optimal_width (n : ℕ) (J : Type) [Fintype J] :
    IsGreatest {v : ℝ | ∃ P : Set (Index (n+1) J → Space S), D.has P ∧ profit X t P = v}
      ((Fintype.card J : ℝ)*curve D X ((n:ℝ)+1+t)) := by
  obtain ⟨P,hp,m,_,_⟩ := greatest hd cl l hx keep ht n Unit
  have e := le_antisymm (test_le hd cl hx keep ht hp) ((upper_iff hd cl hx keep ht).mpr m)
  refine ⟨⟨_,copies_old hp Finset.univ,?_⟩,?_⟩
  · rw [← e,discounted (hd (copies_old hp _)),discounted (hd hp),copies_list,fibre_copies,
      copies_rank (labeled hx (hd hp)),copies_rank (fibre_has (hd hp)),copies_rank (hd hp),Finset.card_univ]
    ring
  rintro _ ⟨Q,hq,rfl⟩
  exact per_input hx ht hd cl keep hq

#print axioms as_cost
#print axioms fibre_copies
#print axioms greatest
#print axioms optimal_width

end Graviterra.ScalarIteration.History
end

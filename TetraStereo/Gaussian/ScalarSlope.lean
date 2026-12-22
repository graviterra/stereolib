import TetraStereo.Gaussian.ScalarPaths

/-!
# Graviterra — finite column bounds control agreement on every relation

An agreement input for X yields a whole path of iterates in the old
relation. The vertical rank can be charged once per transition. This
gives a finite length bound with an exact domain correction.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {n : ℕ} {J : Type} [Fintype J]
  {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)}
  {X : Space S →+ Space S}

def column (X : Space S →+ Space S) (v : J → Space S) (n : ℕ) (p : Index n J) :=
  X^[p.1.val] (v p.2)

def agreement (R : Set (J ⊕ J → Space S)) (X : Space S →+ Space S) :=
  select Sum.inl '' part (residual Sum.inl Sum.inr X) R

omit [Fintype J] in
theorem mem_agreement {v : J → Space S} :
    v ∈ agreement R X ↔ Sum.elim v (X ∘ v) ∈ R := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    have e : Sum.elim (select Sum.inl w) (X ∘ select Sum.inl w) = w := by
      funext p
      cases p with
      | inl => rfl
      | inr j => exact ((res_zero _ _ _ _).mp hw.2 j).symm
    rw [e]
    exact hw.1
  exact fun h => ⟨_,⟨h,(res_zero _ _ _ _).mpr fun _ => rfl⟩,rfl⟩

theorem agreement_has (hr : (ambient S).alg.has R)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) : (ambient S).alg.has (agreement R X) :=
  image_has (select_has (ambient S).alg Sum.inl)
    (part_has (graph_residual Sum.inl Sum.inr hx) hr)

theorem travels (hr : D.has R) (keep : Preserves D X)
    {v : J → Space S} (h : v ∈ agreement R X) (n : ℕ) : column X v n ∈ list X (paths R n) := by
  have step (m : ℕ) : X^[m] ∘ Sum.elim v (X ∘ v) ∈ R := by
    induction m with
    | zero => exact mem_agreement.mp h
    | succ m ih =>
      rw [iterate_succ']
      exact keep hr _ ih
  constructor
  · induction n with
    | zero => exact ⟨_,mem_agreement.mp h,rfl⟩
    | succ n ih =>
      refine ⟨ih,?_⟩
      have e : select (edge n) (column X v (n+1)) = X^[n] ∘ Sum.elim v (X ∘ v) := by
        funext p
        cases p with
        | inl => rfl
        | inr => rfl
      rw [Set.mem_preimage,e]
      exact step n
  apply (res_zero _ _ _ _).mpr
  intro p
  exact iterate_succ_apply' X p.1.val (v p.2)

theorem finite_bound (hd : InAmbient (ambient S) D) (hr : D.has R)
    (hz : D.has Z) (det : VerticalIn R Z)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
    (h : Density D X n) :
    ((n : ℝ)+1) * rank (agreement R X) ≤ rank (start R) + (n : ℝ) * rank Z := by
  have hp := old hr n
  have hl := labeled hx (hd hp)
  have e : agreement R X ⊆ select first '' list X (paths R n) :=
    fun _ hv => ⟨_,travels hr keep hv n,rfl⟩
  have m := mono (ranks S) (agreement_has (hd hr) hx)
    (image_has (select_has (ambient S).alg first) hl) e
  have e' : rank (list X (paths R n)) = rank (select first '' list X (paths R n)) := by
    apply select_rank (ranks S) hl
    intro w hw he
    funext ⟨i,j⟩
    induction i using Fin.induction with
    | zero => exact congrFun he j
    | succ i ih =>
      exact ((res_zero _ _ _ _).mp hw.2 (i,j)).trans ((congrArg X ih).trans X.map_zero)
  exact (mul_le_mul_of_nonneg_left (m.trans_eq e'.symm)
    (show 0 ≤ (n : ℝ)+1 by positivity)).trans ((h hp).trans (cost (hd hr) (hd hz) det n))

#print axioms mem_agreement
#print axioms agreement_has
#print axioms travels
#print axioms finite_bound

end Graviterra.ScalarIteration
end

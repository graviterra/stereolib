import TetraStereo.Gaussian.ScalarColumnThreshold

/-!
# Graviterra — visible recurrences are sharp separating observations

One old relation imposes a monic recurrence of order d. Its d input
coordinates are arbitrary. An action obeying this recurrence returns
the full first coordinate. An avoiding action returns only zero.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain ScalarMatrixRules
variable {S : Hat.System} {D : Old (Space S)} {U X : Space S →+ Space S}
  {d : ℕ} (b : Fin d → Space S →+ Space S)

def equation : Set (Index d Unit → Space S) :=
  {v | (∑ i, b i (v (i.castSucc,()))) = v (Fin.last d,())}

theorem named_sum [Module ℚ (Space S)] (l : WithLinear D ℚ)
    (hb : ∀ i, D.has (ScalarTerms.graph (b i))) (s : Finset (Fin d)) :
    Form D (fun v => ∑ i ∈ s, b i (v i)) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using form_zero (I := Fin d) D
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact form_add l (D.pull (fun j : Bool => if j then none else some i) (hb i)) ih

theorem equation_old [Module ℚ (Space S)] (l : WithLinear D ℚ)
    (hb : ∀ i, D.has (ScalarTerms.graph (b i))) : D.has (equation b) :=
  D.pull (fun o : Option (Fin d) => o.elim (Fin.last d,()) (fun i => (i.castSucc,())))
    (named_sum b l hb .univ)

theorem input_full : select prev '' equation b = univ := by
  apply eq_univ_of_forall
  intro v
  let f := fun i => v (i,())
  let y := ∑ i, b i (f i)
  let w : Index d Unit → Space S :=
    fun p => Fin.snoc (α := fun _ : Fin (d+1) => Space S) f y p.1
  have e (i : Fin d) : w (i.castSucc,()) = v (i,()) := by simp only [w,Fin.snoc_castSucc,f]
  refine ⟨w,?_,funext fun p => e p.1⟩
  change (∑ i, b i (w (i.castSucc,()))) = w (Fin.last d,())
  simp only [e,w,Fin.snoc_last,y,f]

theorem input_injective (v : Index d Unit → Space S) (h : v ∈ equation b)
    (he : select prev v = 0) : v = 0 := by
  funext ⟨i,j⟩
  induction i using Fin.lastCases with
  | cast k => exact congrFun he (k,j)
  | last =>
    have e (k : Fin d) : v (k.castSucc,()) = 0 := congrFun he (k,())
    have hh : (∑ k, b k (v (k.castSucc,()))) = v (Fin.last d,()) := h
    simp only [e,AddMonoidHom.map_zero,Finset.sum_const_zero] at hh
    exact hh.symm

theorem input_rank : rank (select prev '' equation b) = (d : ℝ) := by
  rw [input_full]
  have h : rank (univ : Set (Fin d × Unit → Space S)) =
      (Fintype.card (Fin d × Unit) : ℝ) := (ranks S).whole
  simpa using h

theorem equation_rank (hp : (ambient S).alg.has (equation b)) :
    rank (equation b) = (d : ℝ) :=
  (select_rank (ranks _) hp prev (input_injective b)).trans (input_rank b)

theorem zero_test (h : Avoids D U) (hp : D.has (equation b)) :
    score (ranked S) (equation b) prev next first U = 0 := by
  have e : response (equation b) prev next first U = {0} := by
    apply Subset.antisymm
    · rintro _ ⟨w,hw,rfl⟩
      have eq : select prev w = 0 := h hp (bot_has D) prev next
        (fun v hv e => by rw [input_injective b v hv e]; exact (select next).map_zero)
        w hw.1 (funext ((res_zero _ _ _ _).mp hw.2))
      rw [input_injective b _ hw.1 eq]
      exact (select first).map_zero
    have z : (0 : Index d Unit → Space S) ∈ equation b := by
      simp [equation]
    exact singleton_subset_iff.mpr ⟨0,⟨z,(residual prev next U).map_zero⟩,(select first).map_zero⟩
  rw [score,e]
  exact (ranks S).empty

#print axioms equation_old
#print axioms input_full
#print axioms input_injective
#print axioms equation_rank
#print axioms zero_test

end Graviterra.ScalarIteration
end

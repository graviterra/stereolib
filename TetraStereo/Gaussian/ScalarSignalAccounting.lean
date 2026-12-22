import TetraStereo.Gaussian.ScalarSignalPath

/-!
# Graviterra — one input charge for an entire history

The initial input range of the shorter run contains both the input
and the output of the first witness of a longer run. The residual
thus lands in that range. The same rank is subtracted from the
possible tails when the first witness vanishes.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {U : Space S →+ Space S}
  {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {P Q : Set (I → Space S)} {H : Set (J → Space S)}
  (i o : J → I)
  (hd : InAmbient (ambient S) D)
  (hu : (ambient S).alg.has (ScalarTerms.graph U)) (keep : Preserves D U)
  (hp : D.has P)

include hd hu keep hp in
theorem slice_bound (hq : D.has Q) (hh : D.has H)
    (inc : Q ⊆ P) (left : select i '' Q ⊆ H) (right : select o '' Q ⊆ H) :
    rank Q ≤ rank H + rank (part (residual i o U) P) := by
  have g := graph_residual i o hu
  have a : residual i o U '' Q ⊆ H := by
    rintro _ ⟨v,hv,rfl⟩
    exact (ambient S).diff (hd hh) (right ⟨v,hv,rfl⟩) (keep hh _ (left ⟨v,hv,rfl⟩))
  have b : part (residual i o U) Q ⊆ part (residual i o U) P :=
    fun _ h => ⟨inc h.1,h.2⟩
  exact (nullity (ranks S) g (hd hq)).trans_le (add_le_add
    (mono (ranks S) (image_has g (hd hq)) (hd hh) a)
    (mono (ranks S) (part_has g (hd hq)) (part_has g (hd hp)) b))

def input (i : J → I) (j : J) : Index n I := (0,i j)

include hd hp in
theorem tail_bound (n : ℕ) :
    rank (part (select first) (run i o P (n+1))) ≤ rank (part (select (input i)) (run i o P n)) := by
  have a := hd (available i o hp (n+1))
  have b := hd (available i o hp n)
  have z := part_has (select_has (ambient S).alg first) a
  have e := select_rank (ranks S) z next (by
    intro v hv h
    funext ⟨t,j⟩
    induction t using Fin.cases with
    | zero => exact congrFun hv.2 j
    | succ t => exact congrFun h (t,j))
  apply e.trans_le
  apply mono (ranks S) (image_has (select_has (ambient S).alg next) z)
    (part_has (select_has (ambient S).alg (input i)) b)
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨back i o hv.1,funext fun j => ((hv.1.2 0 j).symm.trans (congrFun hv.2 (o j)))⟩

include hd hu keep hp

theorem step (n : ℕ) :
    rank (run i o P (n+1)) ≤ rank (run i o P n) + rank (part (residual i o U) P) := by
  have a := available i o hp (n+1)
  have b := available i o hp n
  have f := select_has D (first (J := I) (n := n+1))
  have g := select_has D (input (n := n) i)
  have u := ScalarMatrixRules.map_image f a
  have w := ScalarMatrixRules.map_image g b
  have s := slice_bound i o hd hu keep hp u w (image_subset_iff.mpr (fun _ h => (h.1 0).1))
    (by rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩; exact ⟨_,front i o hv,rfl⟩)
    (by rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩; exact ⟨_,back i o hv,funext fun j => (hv.2 0 j).symm⟩)
  have c : rank (run i o P (n+1)) = rank (select first '' run i o P (n+1)) +
      rank (part (select first) (run i o P (n+1))) := nullity (ranks S) (hd f) (hd a)
  have d : rank (run i o P n) = rank (select (input i) '' run i o P n) +
      rank (part (select (input i)) (run i o P n)) := nullity (ranks S) (hd g) (hd b)
  rw [c,d,add_right_comm _ (rank (part (select (input i)) (run i o P n)))]
  exact add_le_add s (tail_bound i o hd hp n)

theorem total (n : ℕ) :
    rank (run i o P n) ≤ rank (select i '' P) + ((n:ℝ)+1)*rank (part (residual i o U) P) := by
  induction n with
  | zero =>
    have a := available i o hp 0
    have f := select_has D (first (J := I) (n := 0))
    have e := select_rank (ranks S) (hd a) first (by
      intro v _ h
      funext ⟨t,j⟩
      have t0 : t = 0 := Fin.ext (by omega)
      subst t
      exact congrFun h j)
    have inc : select first '' run i o P 0 ⊆ P := image_subset_iff.mpr fun _ h => (h.1 0).1
    rw [Nat.cast_zero,zero_add,one_mul]
    exact e.trans_le (slice_bound i o hd hu keep hp
      (ScalarMatrixRules.map_image f a) (ScalarMatrixRules.map_image (select_has D i) hp)
      inc (image_mono inc) (by rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩; exact (hv.1 0).2))
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (step i o hd hu keep hp n).trans (add_le_add ih le_rfl)

#print axioms slice_bound
#print axioms tail_bound
#print axioms step
#print axioms total

end Graviterra.ScalarIteration.Signal
end

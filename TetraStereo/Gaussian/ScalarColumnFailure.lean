import TetraStereo.Gaussian.ScalarSlope

/-!
# Graviterra — one old quotient defeats every sufficiently long column

An agreement outside the zero class gives a strict rank excess after
adding the two copies of the zero class. Every long enough path in that
same relation violates the proposed column bound. The length estimate
uses only the three ranks of the agreement, domain and zero class.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)} {X : Space S →+ Space S}
  (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include hd l hx keep

theorem witness (h : ¬ Avoids D X) :
    ∃ (J : Type) (_ : Fintype J) (R : Set (J ⊕ J → Space S)) (Z : Set (J → Space S)),
      D.has R ∧ D.has Z ∧ VerticalIn R Z ∧ rank Z < rank (agreement R X) := by
  unfold Avoids at h
  push Not at h
  obtain ⟨I,J,_,inst,P,Z,hp,hz,i,o,det,v,hv,he,bad⟩ := h
  let f := select (V := Space S) (Sum.elim i o)
  let R := plus (f '' P) (rect Z Z)
  have hr : D.has R := ScalarMatrixRules.sum l
    (ScalarMatrixRules.map_image (select_has D _) hp)
    (D.cap (D.pull Sum.inl hz) (D.pull Sum.inr hz))
  have z := (ambient S).zero (hd hz)
  have sub : Z ⊆ agreement R X := by
    intro u hu
    apply mem_agreement.mpr
    exact ⟨0,⟨0,(ambient S).zero (hd hp),f.map_zero⟩,Sum.elim u (X ∘ u),⟨hu,keep hz u hu⟩,zero_add _⟩
  have mem : select i v ∈ agreement R X := by
    have hfv : f v ∈ R := ⟨_,⟨v,hv,rfl⟩,0,⟨z,z⟩,add_zero _⟩
    exact ⟨f v,⟨hfv,(res_zero _ _ _ _).mpr (fun j => congrFun he j)⟩,rfl⟩
  refine ⟨J,inst,R,Z,hr,hz,?_,(ranks S).strict (hd hz) (agreement_has (hd hr) hx)
    sub (fun e => bad (e.symm.subset mem))⟩
  rintro _ ⟨_,⟨x,hx',rfl⟩,y,hy,rfl⟩ e
  have input : select i x ∈ Z := by
    have h' : select i x + y ∘ Sum.inl = 0 := e
    have ih : select i x + y ∘ Sum.inl ∈ Z := h'.symm ▸ z
    simpa only [add_sub_cancel_right] using (ambient S).diff (hd hz) ih hy.1
  show select o x + y ∘ Sum.inr ∈ Z
  simpa only [zero_sub,sub_neg_eq_add] using (ambient S).diff (hd hz)
    (det x hx' input) ((ambient S).diff (hd hz) z hy.2)

theorem failure (h : ¬ Avoids D X) :
    ∃ (J : Type) (_ : Fintype J) (R : Set (J ⊕ J → Space S)) (Z : Set (J → Space S)),
      D.has R ∧ D.has Z ∧ VerticalIn R Z ∧ rank Z < rank (agreement R X) ∧
      ∀ n : ℕ, (rank (start R) - rank Z) / (rank (agreement R X) - rank Z) < (n : ℝ)+1 →
        ¬ Density D X n := by
  obtain ⟨J,inst,R,Z,hr,hz,det,lt⟩ := witness hd l hx keep h
  refine ⟨J,inst,R,Z,hr,hz,det,lt,?_⟩
  intro n hn den
  have b := finite_bound hd hr hz det hx keep den
  have m := (div_lt_iff₀ (sub_pos.mpr lt)).mp hn
  linarith only [b,m]

theorem eventually_fails (h : ¬ Avoids D X) : ∃ N, ∀ n ≥ N, ¬ Density D X n := by
  obtain ⟨J,inst,R,Z,_,_,_,_,f⟩ := failure hd l hx keep h
  obtain ⟨N,hN⟩ := exists_nat_gt ((rank (start R) - rank Z) /
    (rank (agreement R X) - rank Z))
  refine ⟨N,fun n hn => f n (hN.trans ?_)⟩
  exact lt_add_of_le_of_pos (Nat.cast_le.mpr hn) zero_lt_one

#print axioms witness
#print axioms failure
#print axioms eventually_fails

end Graviterra.ScalarIteration
end

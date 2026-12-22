import TetraStereo.Gaussian.ScalarInfinity
import TetraStereo.Gaussian.ScalarArity
import TetraStereo.Gaussian.ScalarMatrixRules

/-!
# Graviterra — an observable obstruction to vector conjugacy

An old relation that is single-valued modulo an old subspace cannot
agree with the hidden operator outside that subspace. No rank preservation
is asked of a change of vectors that keeps every old predicate setwise.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets
variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} {X Y : V →+ V}

/-- On tuples, test every old relation with a single value modulo Z.
If it agrees with X then its input vanishes in the quotient. -/
def Avoids (D : Old V) (X : V →+ V) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I → V)} {Z : Set (J → V)},
    D.has P → D.has Z → ∀ i o : J → I,
    (∀ v ∈ P, select i v ∈ Z → select o v ∈ Z) →
    ∀ v ∈ P, select o v = X ∘ select i v → select i v ∈ Z

theorem Avoids.conjugate (a : Avoids D X) (g : V ≃ V)
    (hg : ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P →
      ∀ v, v ∈ P ↔ g ∘ v ∈ P)
    (eq : ∀ x, g (X x) = Y (g x)) : Avoids D Y := by
  intro I J _ _ P Z hp hz i o det v hv he
  let w := g.symm ∘ v
  have e : g ∘ w = v := funext fun _ => g.apply_symm_apply _
  have hw : w ∈ P := (hg hp w).mpr (by rwa [e])
  have heu : select o w = X ∘ select i w := by
    funext j
    apply g.injective
    change g (w (o j)) = g (X (w (i j)))
    rw [eq,show g (w (o j)) = v (o j) from congrFun e _,
      show g (w (i j)) = v (i j) from congrFun e _]
    exact congrFun he j
  have t := (hg hz _).mp (a hp hz i o det w hw heu)
  have ee : g ∘ select i w = select i v := funext fun _ => congrFun e _
  rwa [ee] at t

variable (M : Setup H D C q U)
include M

theorem Setup.quotient [Fintype J] {P : Set (J ⊕ J → V)} {Z : Set (J → V)}
    (hp : D.has P) (hz : D.has Z) (hzp : rect Z Z ⊆ P)
    (det : ∀ v ∈ P, v ∘ Sum.inl ∈ Z → v ∘ Sum.inr ∈ Z) :
    select Sum.inl '' part (residual Sum.inl Sum.inr (U 0)) P = Z := by
  let K := part (residual Sum.inl Sum.inr (U 0)) P
  let W := part (select (Sum.inl : J → J ⊕ J)) P
  have hk : H.alg.has K :=
    part_has (res_has M.ranks M.full Sum.inl Sum.inr (.inr 0)) (M.old hp)
  have hw : H.alg.has W := part_has (select_has H.alg _) (M.old hp)
  have he : S.G.d W = S.G.d (select Sum.inr '' W) := by
    apply select_rank M.ranks hw
    intro v hv h
    funext j
    cases j with
    | inl j => exact congrFun hv.2 j
    | inr j => exact congrFun h j
  have hsub : select Sum.inr '' W ⊆ Z := by
    rintro _ ⟨v,hv,rfl⟩
    exact det v hv.1 (show select Sum.inl v ∈ Z by rw [hv.2]; exact H.zero (M.old hz))
  have le := he.trans_le (mono M.ranks (image_has (select_has H.alg _) hw) (M.old hz) hsub)
  have eq : S.G.d K = S.G.d (select Sum.inl '' K) := by
    apply select_rank M.ranks hk
    intro v hv h
    have r := (res_zero _ _ _ _).mp hv.2
    funext j
    cases j with
    | inl j => exact congrFun h j
    | inr j => exact (r j).trans ((congrArg (U 0) (congrFun h j)).trans (U 0).map_zero)
  have rev : Z ⊆ select Sum.inl '' K := by
    intro v hv
    refine ⟨Sum.elim v (U 0 ∘ v),⟨hzp ⟨hv,M.keepU 0 hz v hv⟩,?_⟩,rfl⟩
    exact (res_zero _ _ _ _).mpr (fun _ => rfl)
  by_contra ne
  have lt := M.ranks.strict (M.old hz) (image_has (select_has H.alg _) hk) rev (Ne.symm ne)
  exact lt.not_ge (eq.symm.trans_le ((M.vertical_le hp Sum.inl Sum.inr).trans le))

theorem Setup.avoids [Module ℚ V] (l : WithLinear D ℚ) : Avoids D (U 0) := by
  intro I J _ _ P Z hp hz i o det v hv he
  let f := select (V := V) (Sum.elim i o)
  let R := plus (f '' P) (rect Z Z)
  have hr : D.has R := ScalarMatrixRules.sum l
    (ScalarMatrixRules.map_image (select_has D _) hp)
    (D.cap (D.pull Sum.inl hz) (D.pull Sum.inr hz))
  have hs : rect Z Z ⊆ R := by
    intro w hw
    exact ⟨0,⟨0,H.zero (M.old hp),f.map_zero⟩,w,hw,zero_add _⟩
  have hzero : (0 : J → V) ∈ Z := H.zero (M.old hz)
  have hd : ∀ w ∈ R, w ∘ Sum.inl ∈ Z → w ∘ Sum.inr ∈ Z := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,z,hz',rfl⟩ h
    have input : select i x ∈ Z := by
      have hh : select i x + z ∘ Sum.inl ∈ Z := h
      simpa only [add_sub_cancel_right] using H.diff (M.old hz) hh hz'.1
    show select o x + z ∘ Sum.inr ∈ Z
    simpa only [zero_sub,sub_neg_eq_add] using H.diff (M.old hz)
      (det x hx input) (H.diff (M.old hz) hzero hz'.2)
  have hfv : f v ∈ R := ⟨_,⟨v,hv,rfl⟩,0,⟨hzero,hzero⟩,add_zero _⟩
  refine (M.quotient hr hz hs hd).subset ⟨f v,⟨hfv,?_⟩,rfl⟩
  exact (res_zero _ _ _ _).mpr fun j => congrFun he j

#print axioms Avoids.conjugate
#print axioms Setup.quotient
#print axioms Setup.avoids

end Graviterra.ScalarTable
end

import TetraStereo.Gaussian.ScalarSingleMotion

/-!
# Graviterra — one output coordinate suffices

All finite systems of response equations are allowed, but only the rank
of a single selected coordinate must be compared. To add one output,
rank-nullity uses that unary test after pinning every earlier output to
zero. The pinned domain is still old, even with repeated input or output
addresses.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set ScalarTerms ScalarTable ScalarWitness

section
open ScalarMeets
variable {V I J K L : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V}

def Unary (S : Space V κ) (D : Old V) (X Y : V →+ V) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I → V)}, D.has P →
    ∀ (i o : J → I) (k : I),
      score S P i o (fun _ : Unit => k) X = score S P i o (fun _ : Unit => k) Y

def pinned (P : Set (I → V)) (k : Option K → I) : Set (I → V) :=
  P ∩ {v | v ∘ (k ∘ some) ∈ ({0} : Set (K → V))}

theorem pin [Fintype I] [Fintype K] {P : Set (I → V)} (hp : D.has P)
    (k : Option K → I) : D.has (pinned P k) :=
  D.cap hp (D.pull (k ∘ some) (bot_has D))

variable (P : Set (I → V)) (i o : J → I) (k : Option K → I) (Z : V →+ V)

lemma response_reindex (r : K → I) (e : K ≃ L) :
    {u : L → V | u ∘ e ∈ response P i o r Z} = response P i o (r ∘ e.symm) Z := by
  ext u
  constructor
  · rintro ⟨v,hv,eq⟩
    exact ⟨v,hv,funext fun j => (congrFun eq (e.symm j)).trans
      (congrArg u (e.apply_symm_apply j))⟩
  rintro ⟨v,hv,eq⟩
  exact ⟨v,hv,funext fun j => (congrArg (v ∘ r) (e.symm_apply_apply j)).symm.trans
    (congrFun eq (e j))⟩

lemma response_drop :
    ScalarSyntax.drop (response P i o k Z) = response P i o (k ∘ some) Z := by
  ext u
  constructor
  · rintro ⟨_,v,hv,e⟩
    exact ⟨v,hv,funext fun j => congrFun e (some j)⟩
  rintro ⟨v,hv,e⟩
  refine ⟨v (k none),v,hv,?_⟩
  funext j
  cases j with
  | none => rfl
  | some j => exact congrFun e j

lemma response_fibre :
    vert (response P i o k Z) =
      read (response (pinned P k) i o (fun _ : Unit => k none) Z) := by
  ext x
  constructor
  · rintro ⟨v,⟨hv,h⟩,e⟩
    exact ⟨v,⟨⟨hv,funext fun j => congrFun e (some j)⟩,h⟩,
      funext fun _ => congrFun e none⟩
  rintro ⟨v,⟨⟨hv,e⟩,h⟩,eq⟩
  refine ⟨v,⟨hv,h⟩,?_⟩
  funext j
  cases j with
  | none => exact congrFun eq ()
  | some j => exact congrFun (show v ∘ (k ∘ some) = 0 from e) j

variable [Fintype I] [Fintype J] [Fintype K]

theorem option_score (T : Ranks H) (hp : H.alg.has P)
    (hz : H.alg.has (ScalarTerms.graph Z)) :
    score S P i o k Z =
      score S P i o (k ∘ some) Z + score S (pinned P k) i o (fun _ : Unit => k none) Z := by
  unfold score
  rw [option_rank T (ScalarJoint.response_in hp hz i o k),response_drop,response_fibre,
    ← T.one (ScalarJoint.response_in (pin hp k) hz i o (fun _ : Unit => k none))]

def UnaryError (S : Space V κ) (D : Old V) (X Y : V →+ V) (δ : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {P : Set (I → V)}, D.has P →
    ∀ (i o : J → I) (k : I),
      |score S P i o (fun _ : Unit => k) X - score S P i o (fun _ : Unit => k) Y| ≤ δ

theorem unary_error_zero : UnaryError S D X Y 0 ↔ Unary S D X Y := by
  simp only [UnaryError,Unary,abs_nonpos_iff,sub_eq_zero]

theorem arity_error (T : Ranks H) (hd : InAmbient H D)
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y))
    {δ : ℝ} (a : UnaryError S D X Y δ) {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
    {R : Set (A → V)} (hr : D.has R) (f g : B → A) :
    ∀ q : W → A, |score S R f g q X - score S R f g q Y| ≤ (Fintype.card W : ℝ) * δ := by
  revert R
  refine Fintype.induction_empty_option (P := fun W [_] =>
    ∀ {R : Set (A → V)}, D.has R → ∀ q : W → A,
      |score S R f g q X - score S R f g q Y| ≤ (Fintype.card W : ℝ) * δ)
    ?_ ?_ ?_ W
  · intro L M _ e ih R hr q
    letI := Fintype.ofEquiv M e.symm
    unfold score
    rw [reindex_rank T (ScalarJoint.response_in (hd hr) hx f g q) e.symm,
      reindex_rank T (ScalarJoint.response_in (hd hr) hy f g q) e.symm,
      response_reindex,response_reindex,← Fintype.card_congr e]
    exact ih hr (q ∘ e)
  · intro R hr q
    have z (Z : V →+ V) (hz : H.alg.has (ScalarTerms.graph Z)) :
        response R f g q Z = {0} := by
      ext v
      have e : v = 0 := funext fun j => j.elim
      rw [e]
      exact iff_of_true (H.zero (ScalarJoint.response_in (hd hr) hz f g q)) rfl
    unfold score
    rw [z X hx,z Y hy]
    simp
  intro L _ ih R hr q
  rw [option_score R f g q X T (hd hr) hx,option_score R f g q Y T (hd hr) hy,
    add_sub_add_comm,Fintype.card_option,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact (abs_add_le _ _).trans (add_le_add (ih hr (q ∘ some)) (a (pin hr q) f g (q none)))

theorem agrees_iff_unary (T : Ranks H) (hd : InAmbient H D)
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y)) :
    Agrees S D X Y ↔ Unary S D X Y := by
  constructor
  · exact fun a {_ _} [_] [_] {_} hp i o k => a hp i o (fun _ : Unit => k)
  intro a A B W _ _ _ R hr f g q
  simpa only [mul_zero,abs_nonpos_iff,sub_eq_zero] using
    arity_error T hd hx hy (unary_error_zero.mpr a) hr f g q

end

open Hat
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y : Space S →+ Space S}

theorem unary_iff_motion (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) :
    Unary (ranked S) D X Y ↔ ∃ g, Motion D X Y g :=
  (agrees_iff_unary (ranks S) hd hx hy).symm.trans (agrees_iff_motion hd l hx hy)

#print axioms response_fibre
#print axioms option_score
#print axioms arity_error
#print axioms agrees_iff_unary
#print axioms unary_iff_motion

end Graviterra.ScalarSingle
end

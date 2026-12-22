import TetraStereo.Gaussian.ScalarSingleUnary

/-!
# Graviterra — countably many real numbers classify the marked diagram

For a separable old diagram the same countable list works for all
arithmetic operators. Each number is a one-output score. An error at
most δ on the list gives error at most kδ on every k-output test.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Set Function ScalarTerms ScalarTable

section
open ScalarMeets
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {X Y : V →+ V} {n : ℕ}

def encode (P : Set (I → V)) (i o : J → I) (k : I) (e : J ≃ Fin n) :=
  {z : Sorts Unit n → V | ∃ v ∈ P, z (.inl ()) = v k ∧ ∀ j,
    z (.inr (none,e j)) = v (i j) ∧ z (.inr (some false,e j)) = v (o j)}

theorem encode_old [Fintype I] [Fintype J] {P : Set (I → V)} (hp : D.has P)
    (i o : J → I) (k : I) (e : J ≃ Fin n) : D.has (encode P i o k e) := by
  let r (a : Sorts Unit n) (b : I) : Bool → Sorts Unit n ⊕ I :=
    fun s => if s then .inr b else .inl a
  have h (a b) : D.has {w : Sorts Unit n ⊕ I → V | w (.inl a) = w (.inr b)} :=
    D.pull (r a b) D.diag
  exact D.project (I := Sorts Unit n) (J := I) (D.cap (D.pull Sum.inr hp)
    (D.cap (h (.inl ()) k) (D.all _ fun j => D.cap
      (h (.inr (none,e j)) (i j)) (h (.inr (some false,e j)) (o j)))))

theorem encoded (P : Set (I → V)) (i o : J → I) (k : I) (e : J ≃ Fin n) (Z : V →+ V) :
    see Z Z (encode P i o k e) = response P i o (fun _ : Unit => k) Z := by
  ext u
  constructor
  · rintro ⟨w,v,hv,a,b⟩
    have same (j : J) : w (e j) = v (i j) := (b j).1
    refine ⟨v,⟨hv,(res_zero ..).mpr ?_⟩,funext fun _ => Eq.symm a⟩
    exact fun j => (show Z (w (e j)) = v (o j) from (b j).2).symm.trans
      (congrArg Z (same j))
  rintro ⟨v,⟨hv,b⟩,rfl⟩
  refine ⟨v ∘ i ∘ e.symm,v,hv,rfl,?_⟩
  intro j
  have eq : (v ∘ i ∘ e.symm) (e j) = v (i j) :=
    congrArg (v ∘ i) (e.symm_apply_apply j)
  exact ⟨eq,(congrArg Z eq).trans ((res_zero ..).mp b j).symm⟩

theorem dense_error (T : Ranks H) (hd : InAmbient H D)
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y))
    (p : ℕ → Set (Sorts Unit n → V)) (hp : ∀ j, D.has (p j))
    {P : Set (Sorts Unit n → V)} (old : D.has P)
    (near : ∀ ε : ℝ, 0 < ε → ∃ j, ScalarTable.dist S P (p j) < ε)
    {δ : ℝ} (err : ∀ j, |value S (p j) X X - value S (p j) Y Y| ≤ δ) :
    |value S P X X - value S P Y Y| ≤ δ := by
  by_contra! big
  obtain ⟨j,d⟩ := near _ (half_pos (sub_pos.mpr big))
  have x := (lipschitz T hx hx (hd old) (hd (hp j))).trans_lt d
  have y := (lipschitz T hy hy (hd old) (hd (hp j))).trans_lt d
  rw [abs_sub_comm] at y
  have b := (abs_sub_le (value S P X X) (value S (p j) X X) (value S P Y Y)).trans
    (add_le_add le_rfl (abs_sub_le _ (value S (p j) Y Y) _))
  linarith only [b,x,y,err j]

theorem countable_tests (T : Ranks H) (hd : InAmbient H D) (dense : ScalarTable.Dense S D) :
    ∃ p : (n : ℕ) → ℕ → Set (Sorts Unit n → V), (∀ n j, D.has (p n j)) ∧
      ∀ (X Y : V →+ V), H.alg.has (ScalarTerms.graph X) → H.alg.has (ScalarTerms.graph Y) →
        ∀ δ : ℝ, (∀ n j, |value S (p n j) X X - value S (p n j) Y Y| ≤ δ) ↔
          UnaryError S D X Y δ := by
  choose p old near using dense
  refine ⟨p,old,?_⟩
  intro X Y hx hy δ
  constructor
  · intro err A B _ _ P hp i o k
    let e := Fintype.equivFin B
    have he := encode_old hp i o k e
    have d := dense_error T hd hx hy _ (old _) he (near _ _ he) (err _)
    unfold value at d
    rw [← T.one (H.alg.observe (hd he) hx hx),← T.one (H.alg.observe (hd he) hy hy),
      encoded,encoded] at d
    exact d
  intro err n j
  unfold value
  rw [← T.one (H.alg.observe (hd (old n j)) hx hx),← T.one (H.alg.observe (hd (old n j)) hy hy),
    ← response_eq,← response_eq]
  exact err (old n j) input output (.inl ())

end

open Hat
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}

theorem classification (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (dense : ScalarTable.Dense (ranked S) D) :
    ∃ p : (n : ℕ) → ℕ → Set (Sorts Unit n → Space S), (∀ n j, D.has (p n j)) ∧
      ∀ (X Y : Space S →+ Space S),
        (ambient S).alg.has (ScalarTerms.graph X) → (ambient S).alg.has (ScalarTerms.graph Y) →
        ((∀ n j, value (ranked S) (p n j) X X = value (ranked S) (p n j) Y Y) ↔
          ∃ g, Motion D X Y g) := by
  obtain ⟨p,hp,r⟩ := countable_tests (ranks S) hd dense
  refine ⟨p,hp,?_⟩
  intro X Y hx hy
  rw [← unary_iff_motion hd l hx hy,← unary_error_zero,← r X Y hx hy]
  simp only [abs_nonpos_iff,sub_eq_zero]

#print axioms encode_old
#print axioms encoded
#print axioms dense_error
#print axioms countable_tests
#print axioms classification

end Graviterra.ScalarSingle
end

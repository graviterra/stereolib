import TetraStereo.Gaussian.ScalarTable

/-!
# Graviterra — graph arithmetic and sums of distinguished predicates

All auxiliary coordinates are explicitly eliminated. This supplies closure
under the operations needed for specialization without a scalar extension.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarWitness ScalarMeets ScalarTerms Cardinal
variable {V I J W : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} [Fintype I] [Fintype J] [Fintype W]

def select (f : J → I) : (I → V) →+ (J → V) where
  toFun u := u ∘ f
  map_zero' := rfl
  map_add' _ _ := rfl

def act (X : V →+ V) (J : Type) : (J → V) →+ (J → V) where
  toFun u := X ∘ u
  map_zero' := by ext; simp
  map_add' u v := by ext; simp

lemma map_has {X : V →+ V} (h : D.has (graph X)) (f : J → I) :
    D.has (plot ((act X J).comp (select f))) := by
  let index (j : J) (b : Bool) : I ⊕ J := if b then .inr j else .inl (f j)
  have e : plot ((act X J).comp (select f)) =
      {u | ∀ j : J, u ∘ index j ∈ ScalarTerms.graph X} := by
    ext u
    change u ∘ Sum.inr = X ∘ (u ∘ Sum.inl ∘ f) ↔ ∀ j : J, X (u (.inl (f j))) = u (.inr j)
    rw [eq_comm, funext_iff]
    rfl
  rw [e]
  exact D.all _ (fun i => D.pull (index i) h)

lemma select_has (D : Old V) (f : J → I) :
    D.has (plot (select f)) :=
  map_has (D := D) (X := AddMonoidHom.id V) D.diag f

lemma act_has {X : V →+ V} (h : D.has (graph X)) :
    D.has (plot (act X J)) :=
  map_has h id

variable (T : Ranks H)

include T in
lemma equal_sum (a b c : J → I) :
    H.alg.has {u : I → V | (u ∘ a) + (u ∘ b) = u ∘ c} := by
  let pos (j : J) : Option Bool → I := plug (fun i => if i then b j else a j) (c j)
  have he : {u : I → V | (u ∘ a) + (u ∘ b) = u ∘ c} =
      {u | ∀ j, u (a j) + u (b j) = u (c j)} := by
    ext
    simp only [mem_setOf_eq, funext_iff, Pi.add_apply, comp_apply]
  rw [he]
  exact H.alg.all _ fun j => H.alg.pull (pos j) T.add

include T in
lemma minus_has {f g : (I → V) →+ (J → V)} (hf : H.alg.has (plot f))
    (hg : H.alg.has (plot g)) : H.alg.has (plot (f - g)) := by
  let a : J → (I ⊕ J) ⊕ (J ⊕ J) := fun j => .inl (.inr j)
  let b : J → (I ⊕ J) ⊕ (J ⊕ J) := fun j => .inr (.inr j)
  let c : J → (I ⊕ J) ⊕ (J ⊕ J) := fun j => .inr (.inl j)
  let i : I → (I ⊕ J) ⊕ (J ⊕ J) := fun j => .inl (.inl j)
  have h := H.alg.project (I := I ⊕ J) (J := J ⊕ J)
    (H.alg.cap (H.alg.pull (Sum.elim i c) hf)
      (H.alg.cap (H.alg.pull (Sum.elim i b) hg) (equal_sum T a b c)))
  convert h using 1
  ext u
  change u ∘ Sum.inr = f (u ∘ Sum.inl) - g (u ∘ Sum.inl) ↔
    ∃ v : J ⊕ J → V, v ∘ Sum.inl = f (u ∘ Sum.inl) ∧ v ∘ Sum.inr = g (u ∘ Sum.inl) ∧
      u ∘ Sum.inr + v ∘ Sum.inr = v ∘ Sum.inl
  rw [eq_sub_iff_add_eq]
  constructor
  · exact fun e => ⟨Sum.elim (f _) (g _),rfl,rfl,e⟩
  rintro ⟨v,h₁,h₂,h₃⟩
  rwa [h₁,h₂] at h₃

def plus (P Q : Set (I → V)) : Set (I → V) :=
  {w | ∃ x ∈ P, ∃ y ∈ Q, x + y = w}

include T in
lemma plus_has {P Q : Set (I → V)} (hp : H.alg.has P) (hq : H.alg.has Q) :
    H.alg.has (plus P Q) := by
  let x : I → I ⊕ (I ⊕ I) := fun i => .inr (.inl i)
  let y : I → I ⊕ (I ⊕ I) := fun i => .inr (.inr i)
  have h := H.alg.project (I := I) (J := I ⊕ I)
    (H.alg.cap (H.alg.pull x hp) (H.alg.cap (H.alg.pull y hq) (equal_sum T x y Sum.inl)))
  convert h using 1
  ext w
  change (∃ u ∈ P, ∃ v ∈ Q, u + v = w) ↔
    ∃ t : I ⊕ I → V, t ∘ Sum.inl ∈ P ∧ t ∘ Sum.inr ∈ Q ∧ t ∘ Sum.inl + t ∘ Sum.inr = w
  exact ⟨fun ⟨u,hu,v,hv,e⟩ => ⟨Sum.elim u v,hu,hv,e⟩,
    fun ⟨_,hu,hv,e⟩ => ⟨_,hu,_,hv,e⟩⟩

omit [Fintype I] [Fintype J] in
lemma plus_image (f : (I → V) →+ (J → V)) (P Q : Set (I → V)) :
    f '' (plus P Q) = plus (f '' P) (f '' Q) := by
  ext x
  constructor
  · rintro ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,(map_add f u v).symm⟩
  rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
  exact ⟨u+v,⟨u,hu,v,hv,rfl⟩,map_add f u v⟩

omit [Fintype I] in
lemma plus_mono {P Q P' Q' : Set (I → V)} (hp : P ⊆ P') (hq : Q ⊆ Q') :
    plus P Q ⊆ plus P' Q' :=
  fun _ ⟨x,hx,y,hy,e⟩ => ⟨x,hp hx,y,hq hy,e⟩

lemma bot_has (D : Old V) : D.has ({0} : Set (I → V)) := by
  have e : ({0} : Set (I → V)) = {u | ∀ i : I, 0 = u i} := by
    ext
    simp [funext_iff,eq_comm]
  rw [e]
  exact D.all _ (fun i => D.sub (fun b : Bool => if b then some i else none) D.diag)

#print axioms map_has
#print axioms minus_has
#print axioms plus_has
#print axioms plus_image

end Graviterra.ScalarTable
end

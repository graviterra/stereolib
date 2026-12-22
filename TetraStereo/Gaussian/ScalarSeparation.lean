import TetraStereo.Gaussian.ScalarVariation

/-!
# Graviterra — from injective differences to uniform rank variation

On every fixed invariant domain, the variation estimate applies to a
family of commuting operators whose pairwise differences are injective.
We prove it for a projection of the kernel, so that existentially
quantified witnesses are allowed.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms Cardinal
variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {P : Set (I → V)} {A : E → V →+ V}

structure Family (H : Ambient S) (A : E → V →+ V) : Prop where
  has : ∀ a, H.alg.has (ScalarTerms.graph (A a))
  commute : ∀ a b x, A a (A b x) = A b (A a x)
  sep : ∀ a b, a ≠ b → ∀ x, A a x = A b x → x = 0

def Stable (A : E → V →+ V) (P : Set (I → V)) : Prop :=
  ∀ a u, u ∈ P → A a ∘ u ∈ P

def residual (i o : J → I) (X : V →+ V) : (I → V) →+ (J → V) :=
  select o - (act X J).comp (select i)

lemma res_apply (i o : J → I) (X : V →+ V) (u : I → V) (j : J) :
    residual i o X u j = u (o j) - X (u (i j)) := rfl

lemma res_zero (i o : J → I) (X : V →+ V) (u : I → V) :
    residual i o X u = 0 ↔ ∀ j, u (o j) = X (u (i j)) := by
  simp only [funext_iff, res_apply, Pi.zero_apply, sub_eq_zero]

variable (T : Ranks H) (F : Family H A) [Fintype I] [Fintype J]

include T F in
lemma res_has (i o : J → I) (a : E) : H.alg.has (plot (residual i o (A a))) :=
  minus_has T (select_has H.alg o) (map_has (F.has a) i)

include T F in
theorem separated (i o : J → I) (hp : H.alg.has P) (stable : Stable A P) :
    Residual H P (fun a => residual i o (A a)) (select i) := by
  refine ⟨hp,res_has T F i o,select_has H.alg i,?_⟩
  intro a b hab
  let Q := part (residual i o (A a)) P
  have hq : H.alg.has Q := part_has (res_has T F i o a) hp
  have subset : residual i o (A b) '' Q ⊆ select i '' Q := by
    rintro _ ⟨u,hu,rfl⟩
    have eq := (res_zero _ _ _ _).mp hu.2
    refine ⟨A a ∘ u - A b ∘ u,⟨H.diff hp (stable a u hu.1) (stable b u hu.1),?_⟩,?_⟩
    · rw [res_zero]
      intro j
      simp only [Pi.sub_apply,comp_apply,eq,map_sub,F.commute b a]
    funext j
    change A a (u (i j)) - A b (u (i j)) = _
    rw [res_apply,eq]
  have eq := image_eq T (res_has T F i o b) (select_has H.alg i) hq (by
    intro u hu
    have he := (res_zero _ _ _ _).mp hu.2
    rw [res_zero]
    constructor
    · intro h
      exact funext fun j => F.sep a b hab _ ((he j).symm.trans (h j))
    intro hz j
    have hi : u (i j) = 0 := congrFun hz j
    rw [he,hi,(A a).map_zero,(A b).map_zero])
  by_contra ne
  exact (T.strict (image_has (res_has T F i o b) hq) (image_has (select_has H.alg i) hq)
    subset ne).ne eq

def seen (P : Set (I → V)) (i o : J → I) (q : I) (X : V →+ V) : Set (Unit → V) :=
  select (fun _ : Unit => q) '' part (residual i o X) P

include T F in
theorem projected [Nonempty E] (i o : J → I) (q : I) (hp : H.alg.has P)
    (stable : Stable A P) :
    ∃ g : ℝ, ∀ s : Finset E,
      (∑ a ∈ s, |S.G.r (read (seen P i o q (A a))) - g|) ≤
        2 * (Fintype.card J : ℝ) := by
  let L := select (V := V) (fun _ : Unit => q)
  let R := fun a => residual i o (A a)
  let Q := part L P
  have hL : H.alg.has (plot L) := select_has H.alg _
  have hq : H.alg.has Q := part_has hL hp
  have sq : Stable A Q := by
    intro a u hu
    have he : u q = 0 := congrFun hu.2 ()
    refine ⟨stable a u hu.1,?_⟩
    ext j
    change A a (u q) = 0
    rw [he,(A a).map_zero]
  refine ⟨baseline S R P - baseline S R Q,?_⟩
  intro s
  have hs := variation T (separated T F i o hp stable) s
  have ht := variation T (separated T F i o hq sq) s
  rw [two_mul]
  refine le_trans ?_ (add_le_add hs ht)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hr := part_has (res_has T F i o a) hp
  have eq : part L (part (R a) P) = part (R a) Q := by
    ext u
    exact and_right_comm
  have hn := nullity T hL hr
  change S.G.d (part (R a) P) = S.G.d (seen P i o q (A a)) + S.G.d (part L (part (R a) P)) at hn
  have ho : H.alg.has (seen P i o q (A a)) := image_has hL hr
  rw [eq,T.one ho] at hn
  have herr :
      S.G.r (read (seen P i o q (A a))) - (baseline S R P - baseline S R Q) =
      (S.G.d (part (R a) P) - baseline S R P) - (S.G.d (part (R a) Q) - baseline S R Q) := by
    linarith only [hn]
  rw [herr]
  exact abs_sub _ _

#print axioms separated
#print axioms projected

end Graviterra.ScalarTable
end

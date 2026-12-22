import TetraStereo.Gaussian.ScalarSharp
import TetraStereo.Gaussian.ScalarResolvent

/-!
# Graviterra — a simultaneous family and its rank profile

Every ordinary parameter can be included alongside every member of
the orbit. In particular there is no choice of a smaller ordinary
base field in the variation estimate.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms
variable {V E I J K : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} (M : Setup H D C q U)

include M in
theorem Setup.separate (c : E) (j : ℕ) (x : V) (e : C c x = U j x) : x = 0 := by
  obtain ⟨L,_,_,hu,hc⟩ := M.orbit j
  obtain ⟨y,rfl⟩ := L.surjective x
  have hy : C c y = U 0 y := L.injective (by rw [hc,hu,e])
  have hz : y = 0 := (M.scalar_gap c).invertible.1 (by
    change C c y - U 0 y = C c 0 - U 0 0
    rw [hy,sub_self,(C c).map_zero,(U 0).map_zero,sub_self])
  rw [hz,L.map_zero]

include M in
theorem Setup.full : Family H (Sum.elim C U) where
  has := by
    rintro (c|i)
    · exact M.ordinary.has c
    exact M.joint.has (.inr i)
  commute := by
    rintro (c|i) (d|j) x
    · exact M.ordinary.commute c d x
    · exact M.commute c j x
    · exact (M.commute d i x).symm
    exact M.joint.commute (.inr i) (.inr j) x
  sep := by
    rintro (c|i) (d|j) h x eq
    · exact M.ordinary.sep c d (fun e => h (congrArg Sum.inl e)) x eq
    · exact M.separate c j x eq
    · exact M.separate d i x eq.symm
    exact M.joint.sep (.inr i) (.inr j) (fun e => h (congrArg Sum.inr
      (Sum.inr_injective e))) x eq

variable [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V)}

include M in
theorem Setup.stable (hp : D.has P) : Stable (Sum.elim C U) P := by
  rintro (c|i)
  · exact M.keepC c hp
  exact M.keepU i hp

def response (P : Set (I → V)) (i o : J → I) (k : K → I) (X : V →+ V) : Set (K → V) :=
  select k '' part (residual i o X) P

lemma response_has {F : E → V →+ V} (T : Ranks H) (f : Family H F) (hp : H.alg.has P)
    (i o : J → I) (k : K → I) (a : E) :
    H.alg.has (response P i o k (F a)) :=
  image_has (select_has H.alg k) (part_has (res_has T f i o a) hp)

omit [Fintype I] [Fintype J] [Fintype K] in
lemma act_response {L : V ≃+ V} (he : act L.toAddMonoidHom I '' P = P)
    {X Y : V →+ V} (hx : ∀ v, L (X v) = Y (L v)) (i o : J → I) (k : K → I) :
    act L.toAddMonoidHom K '' response P i o k X = response P i o k Y := by
  ext u
  constructor
  · rintro ⟨_,⟨v,⟨hv,hr⟩,rfl⟩,rfl⟩
    refine ⟨L ∘ v,⟨he.subset ⟨v,hv,rfl⟩,?_⟩,rfl⟩
    rw [res_zero] at hr ⊢
    intro j
    simp only [comp_apply,hr,hx]
  rintro ⟨v,⟨hv,hr⟩,rfl⟩
  obtain ⟨w,hw,rfl⟩ := he.symm.subset hv
  refine ⟨_,⟨w,⟨hw,?_⟩,rfl⟩,rfl⟩
  rw [res_zero] at hr ⊢
  intro j
  apply L.injective
  rw [hx]
  exact hr j

/-- A parameter domain may involve additional arithmetic labels.
Only invariance under these conjugators is required. -/
def OrbitFixed (H : Ambient S) (C : E → V →+ V) (U : ℕ → V →+ V) (P : Set (I → V)) :=
  ∀ j, ∃ L : V ≃+ V, H.alg.has (ScalarTerms.graph L) ∧
    (∀ v ∈ P, L ∘ v ∈ P) ∧
    (∀ x, L (U 0 x) = U j (L x)) ∧ ∀ c x, L (C c x) = C c (L x)

include M in
theorem Setup.fixed (hp : D.has P) : OrbitFixed H C U P := by
  intro j
  obtain ⟨L,hL,h,hu,hc⟩ := M.orbit j
  exact ⟨L,hL,h hp,hu,hc⟩

include M in
theorem Setup.response_rank (hp : H.alg.has P) (ht : OrbitFixed H C U P)
    (i o : J → I) (k : K → I) (j : ℕ) :
    S.G.d (response P i o k (U j)) = S.G.d (response P i o k (U 0)) := by
  obtain ⟨L,hL,h,hu,_⟩ := ht j
  rw [← act_response (stabilized M.ranks hL hp h) hu]
  exact rank_act M.ranks hL (response_has M.ranks M.full hp i o k (.inr 0))

#print axioms Setup.separate
#print axioms Setup.full
#print axioms Setup.stable
#print axioms Setup.fixed
#print axioms Setup.response_rank

end Graviterra.ScalarTable
end

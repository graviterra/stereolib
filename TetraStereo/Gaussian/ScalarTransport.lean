import TetraStereo.Gaussian.ScalarSpecialization

/-!
# Graviterra — orbit ranks from an actual conjugator

An additive equivalence with a labeled graph that carries old predicates
into themselves preserves them setwise. Intertwining each operator in the
pair transports every observation and preserves its rank.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms Cardinal
variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {n : ℕ}
  {L : V ≃+ V} {P : Set (I → V)}

def Preserves (D : Old V) (L : V → V) : Prop :=
  ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P → ∀ v ∈ P, L ∘ v ∈ P

lemma act_hom (L : V ≃+ V) (I : Type) :
    Injective (act L.toAddMonoidHom I) := by
  intro u v h
  exact funext fun i => L.injective (congrFun h i)

theorem rank_act [Fintype I] (T : Ranks H) (hL : H.alg.has (ScalarTerms.graph L))
    (hp : H.alg.has P) :
    S.G.d (act L.toAddMonoidHom I '' P) = S.G.d P := by
  have g := act_has (J := I) (X := L.toAddMonoidHom) hL
  have h := nullity T g hp
  have eq : part (act L.toAddMonoidHom I) P = {0} := by
    ext u
    exact ⟨fun hu => (act_hom L I) (hu.2.trans (act L.toAddMonoidHom I).map_zero.symm),
      fun he => (show u = 0 from he).symm ▸ (show (0 : I → V) ∈ part _ P from
        ⟨H.zero hp,(act L.toAddMonoidHom I).map_zero⟩)⟩
  rw [eq,T.empty,add_zero] at h
  exact h.symm

theorem stabilized [Fintype I] (T : Ranks H) (hL : H.alg.has (ScalarTerms.graph L))
    (hp : H.alg.has P) (h : ∀ v ∈ P, L ∘ v ∈ P) :
    act L.toAddMonoidHom I '' P = P := by
  by_contra ne
  have hh := image_has (act_has (J := I) (X := L.toAddMonoidHom) hL) hp
  exact (T.strict hh hp (image_subset_iff.mpr h) ne).ne (rank_act T hL hp)

lemma act_observation {X Y X' Y' : V →+ V} (R : Set (Sorts I n → V))
    (he : act L.toAddMonoidHom _ '' R = R)
    (hx : ∀ u, L (X u) = X' (L u)) (hy : ∀ u, L (Y u) = Y' (L u)) :
    act L.toAddMonoidHom I '' see X Y R = see X' Y' R := by
  have fixed (v) : v ∈ R ↔ L ∘ v ∈ R := by
    constructor
    · intro h
      exact (show act L.toAddMonoidHom _ '' R ⊆ R from he.subset) ⟨v,h,rfl⟩
    intro h
    obtain ⟨u,hu,heu⟩ := he.symm.subset h
    have equ : u = v := act_hom L _ heu
    exact equ ▸ hu
  have eq (u : I → V) (w : Fin n → V) : L ∘ Sum.elim u (triple X Y w) =
      Sum.elim (L ∘ u) (triple X' Y' (L ∘ w)) := by
    funext i
    rcases i with _|⟨_|(_|_),i⟩
    · rfl
    · rfl
    · exact hx _
    exact hy _
  ext v
  constructor
  · rintro ⟨u,⟨w,hw⟩,rfl⟩
    have h := (fixed _).mp hw
    rw [eq] at h
    exact ⟨_,h⟩
  rintro ⟨w,hw⟩
  have inv {J : Type} (u : J → V) : L ∘ (L.symm ∘ u) = u :=
    funext fun _ => L.apply_symm_apply _
  refine ⟨L.symm ∘ v,⟨L.symm ∘ w,?_⟩,inv v⟩
  rw [fixed,eq,inv,inv]
  exact hw

theorem transport (T : Ranks H) (hL : H.alg.has (ScalarTerms.graph L))
    {X Y X' Y' : V →+ V} {R : Set (Sorts Unit n → V)}
    (hr : H.alg.has R) (h : ∀ v ∈ R, L ∘ v ∈ R)
    (hX : H.alg.has (ScalarTerms.graph X)) (hY : H.alg.has (ScalarTerms.graph Y))
    (hx : ∀ u, L (X u) = X' (L u)) (hy : ∀ u, L (Y u) = Y' (L u)) :
    value S R X' Y' = value S R X Y := by
  have hp := H.alg.observe hr hX hY
  have eq := act_observation R (stabilized T hL hr h) hx hy
  unfold value
  rw [← eq,← T.one hp,← T.one (image_has (act_has (X := L.toAddMonoidHom) hL) hp)]
  exact rank_act T hL hp

#print axioms rank_act
#print axioms stabilized
#print axioms transport

end Graviterra.ScalarTable
end

import TetraStereo.Gaussian.ScalarContinuity

/-!
# Graviterra — unary agreement determines every finite arity

A single coordinate is removed by rank-nullity. Its vertical fibre is
a unary test in the same language, which makes the induction independent
of the number of old parameters and of their sorts.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets ScalarWitness ScalarPairs
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {F : Bool → V → V}
  [Fintype I] [Fintype J] (T : Ranks H)
include T

theorem select_rank {P : Set (I → V)} (hp : H.alg.has P) (f : J → I)
    (h : ∀ u ∈ P, (select f) u = 0 → u = 0) :
    S.G.d P = S.G.d (select f '' P) := by
  have e : part (select f) P = {0} := by
    ext u
    exact ⟨fun hu => h _ hu.1 hu.2,fun he => (show u = 0 from he).symm ▸
      (show (0 : I → V) ∈ part _ P from ⟨H.zero hp,(select f).map_zero⟩)⟩
  rw [nullity T (select_has H.alg f) hp,e,T.empty,add_zero]

theorem reindex_rank {P : Set (I → V)} (hp : H.alg.has P) (e : I ≃ J) :
    S.G.d P = S.G.d {u : J → V | u ∘ e ∈ P} := by
  have he : select e.symm '' P = {u : J → V | u ∘ e ∈ P} := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      have eq : select e.symm v ∘ e = v := by
        funext i
        exact congrArg v (e.symm_apply_apply i)
      show select e.symm v ∘ e ∈ P
      rwa [eq]
    intro hu
    exact ⟨u ∘ e,hu,funext fun j => congrArg u (e.apply_symm_apply j)⟩
  rw [← he]
  apply select_rank T hp
  intro u _ hu
  funext i
  exact (congrArg u (e.symm_apply_apply i)).symm.trans (congrFun hu (e i))

theorem option_rank {P : Set (Option I → V)} (hp : H.alg.has P) :
    S.G.d P = S.G.d (ScalarSyntax.drop P) + S.G.r (vert P) := by
  let f : Unit → Option I := fun _ => none
  let K := part (select some) P
  have hk : H.alg.has K := part_has (select_has H.alg _) hp
  have hi := image_has (select_has H.alg f) hk
  have hv : read (select f '' K) = vert P := by
    ext v
    constructor
    · rintro ⟨w,⟨hw,h⟩,he⟩
      have eq : plug (0 : I → V) v = w := by
        funext i
        cases i with
        | none => exact (congrFun he ()).symm
        | some i => exact (congrFun h i).symm
      show plug (0 : I → V) v ∈ P
      rwa [eq]
    exact fun h => ⟨plug 0 v,⟨h,rfl⟩,rfl⟩
  have hr := select_rank T hk f (by
    intro u hu h
    funext i
    cases i with
    | none => exact congrFun h ()
    | some i => exact congrFun hu.2 i)
  rw [T.one hi,hv] at hr
  rw [nullity T (select_has H.alg some) hp,drop_eq,hr]

/-- The unary comparison in Facts forces exact preservation of ranks in
all finite powers and for every paired primitive positive formula. -/
theorem term_rank (h : Facts H D F) (b c : Bool) {P : Pair V I} (hp : term D F P) :
    S.G.d (P b) = S.G.d (P c) := by
  revert P
  refine Fintype.induction_empty_option
    (P := fun I [_] => ∀ {P : Pair V I}, term D F P → S.G.d (P b) = S.G.d (P c))
    ?_ ?_ ?_ I
  · intro A B _ e ih P hp
    letI := Fintype.ofEquiv B e.symm
    rw [reindex_rank T (present h hp b) e.symm,reindex_rank T (present h hp c) e.symm]
    exact ih (ScalarTerms.pull D F e.symm hp)
  · intro P hp
    have he (a) : P a = {0} := by
      ext v
      have hv : v = 0 := funext fun i => i.elim
      rw [hv]
      exact iff_of_true (H.zero (present h hp a)) rfl
    rw [he,he]
  intro A _ ih P hp
  rw [option_rank T (present h hp b),option_rank T (present h hp c)]
  exact congrArg₂ (· + ·) (ih (ScalarTerms.drop D F hp))
    (ScalarTerms.rank h (ScalarTerms.direction D F hp) b c)

theorem term_distance (h : Facts H D F) (b c : Bool) {P Q : Pair V I}
    (hp : term D F P) (hq : term D F Q) :
    dist S (P b) (Q b) = dist S (P c) (Q c) := by
  have t : S.G.d (P b ∩ Q b) = S.G.d (P c ∩ Q c) :=
    term_rank T h b c (ScalarTerms.conj D F hp hq)
  unfold dist
  rw [term_rank T h b c hp,term_rank T h b c hq,t]

#print axioms reindex_rank
#print axioms option_rank
#print axioms term_rank
#print axioms term_distance

end Graviterra.ScalarTable
end

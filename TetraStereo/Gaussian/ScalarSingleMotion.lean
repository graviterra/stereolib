import TetraStereo.Gaussian.ScalarSingleComplete
import TetraStereo.Gaussian.ScalarJointCriterion

/-!
# Graviterra — exact classification by the one-operator profile

For arbitrary arithmetic endomorphisms X and Y, agreement of all scores
is equivalent to a rational linear change of coordinates carrying X to Y,
keeping all old predicates, and inducing an onto rank isometry between
the least completed diagrams obtained by adjoining their respective graphs.
The result does not assume a scalar field action by these operators.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set Hat ScalarTerms ScalarPairs ScalarTable Cardinal
open scoped Cardinal
open ScalarJoint (translate)
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y : Space S →+ Space S} {g : Space S ≃ₗ[ℚ] Space S}

structure Motion (D : Old (Space S)) (X Y : Space S →+ Space S)
    (g : Space S ≃ₗ[ℚ] Space S) : Prop where
  maps : ∀ x, g (X x) = Y (g x)
  fixed : ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, D.has P → translate g P = P
  forward : ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, Full (ambient S) D X P →
    Full (ambient S) D Y (translate g P)
  backward : ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, Full (ambient S) D Y P →
    Full (ambient S) D X (translate g.symm P)
  rank : ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, Full (ambient S) D X P →
    Hat.rank (translate g P) = Hat.rank P

theorem Implements.reverse (hg : Implements ℚ (ambient S) D X Y g) :
    Implements ℚ (ambient S) D Y X g.symm := by
  intro I _ P hp u
  have h := hg hp.symm (g.symm ∘ u)
  have e : g ∘ (g.symm ∘ u) = u := funext fun _ => g.apply_symm_apply _
  rw [e] at h
  exact h.symm

theorem Implements.closed (h : Match (ambient S) D X Y) (hg : Implements ℚ (ambient S) D X Y g)
    {I : Type} [Fintype I] {P : Set (I → Space S)} (hp : Full (ambient S) D X P) :
    Full (ambient S) D Y (translate g P) ∧ Hat.rank (translate g P) = Hat.rank P := by
  obtain ⟨Q,hq,rfl⟩ := (full_iff h).mp hp
  rw [translate,hg.setwise hq]
  exact ⟨hq.symm.full,(hq.rank (ranks S) h).symm⟩

theorem Implements.motion (h : Match (ambient S) D X Y) (hg : Implements ℚ (ambient S) D X Y g) :
    Motion D X Y g where
  maps := hg.maps h
  fixed hp := hg.setwise (Formula.limits h (Formula.fixed hp))
  forward hp := (hg.closed h hp).1
  backward hp := (Implements.closed h.symm (Implements.reverse hg) hp).1
  rank hp := (hg.closed h hp).2

theorem exists_motion (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y))
    (a : Agrees (ranked S) D X Y) :
    ∃ g, Motion D X Y g ∧ Implements ℚ (ambient S) D X Y g := by
  have h : Match (ambient S) D X Y := ⟨hd,hx,hy,a⟩
  obtain ⟨j,hj⟩ := implement (ranks S) h ℚ l aleph0_lt_continuum (space_sum S)
  exact ⟨j,hj.motion h,hj⟩

variable {I : Type} [Fintype I] {P Q : Set (I → Space S)}

omit [Fintype I] in
theorem translate_inverse (g : Space S ≃ₗ[ℚ] Space S) (P : Set (I → Space S)) :
    translate g (translate g.symm P) = P := by
  have e : (fun v : I → Space S => g ∘ v) ∘ (fun v => g.symm ∘ v) = id :=
    funext fun _ => funext fun _ => g.apply_symm_apply _
  rw [translate,translate,Set.image_image]
  exact (congrArg (fun f => f '' P) e).trans (Set.image_id _)

theorem Motion.onto (hg : Motion D X Y g) (hp : Full (ambient S) D Y P) :
    ∃ Q, Full (ambient S) D X Q ∧ translate g Q = P :=
  ⟨translate g.symm P,hg.backward hp,translate_inverse g P⟩

theorem Motion.iff (hg : Motion D X Y g) :
    Full (ambient S) D Y (translate g P) ↔ Full (ambient S) D X P := by
  refine ⟨fun h => ?_,hg.forward⟩
  have a := hg.backward h
  have e : translate g.symm (translate g P) = P := translate_inverse g.symm P
  rwa [e] at a

theorem Motion.isometry (hg : Motion D X Y g) (hd : InAmbient (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (hp : Full (ambient S) D X P)
    (hq : Full (ambient S) D X Q) :
    Hat.gap (translate g P) (translate g Q) = Hat.gap P Q := by
  have hcap : Full (ambient S) D X (P ∩ Q) := (complete (ranks S) hd hx).cap hp hq
  have inj : Injective (fun v : I → Space S => g ∘ v) :=
    fun _ _ e => funext fun i => g.injective (congrFun e i)
  have he : translate g P ∩ translate g Q = translate g (P ∩ Q) :=
    (Set.image_inter inj).symm
  unfold Hat.gap
  rw [he,hg.rank hp,hg.rank hq,hg.rank hcap]

theorem Motion.agrees (hg : Motion D X Y g) (hd : InAmbient (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) : Agrees (ranked S) D X Y := by
  intro A J K _ _ _ R hr i o k
  have mem : Full (ambient S) D X (response R i o k X) :=
    ScalarJoint.response_in (D := complete (ranks S) hd hx)
      (extend (ranks S) hd hx hr) (names (ranks S) hd hx) i o k
  have eq : translate g (response R i o k X) = response R i o k Y :=
    act_response (L := g.toAddEquiv) (X := X) (Y := Y) (hg.fixed hr) hg.maps i o k
  have e := hg.rank mem
  rw [eq] at e
  exact e.symm

theorem agrees_iff_motion (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) :
    Agrees (ranked S) D X Y ↔ ∃ g, Motion D X Y g := by
  constructor
  · intro a
    obtain ⟨j,hj,_⟩ := exists_motion hd l hx hy a
    exact ⟨j,hj⟩
  rintro ⟨j,hj⟩
  exact hj.agrees hd hx

#print axioms Implements.motion
#print axioms exists_motion
#print axioms Motion.onto
#print axioms Motion.iff
#print axioms Motion.isometry
#print axioms Motion.agrees
#print axioms agrees_iff_motion

end Graviterra.ScalarSingle
end

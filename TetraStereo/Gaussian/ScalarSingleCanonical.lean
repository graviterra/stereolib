import TetraStereo.Gaussian.ScalarSingleMotion

/-!
# Graviterra — a canonical map of the completed diagrams

The implementing rational linear map need not be unique. Its action on
the completed predicates is forced. Every implementing rank isometry
induces the same equivalence in each finite arity.
-/

noncomputable section
namespace Graviterra.ScalarSingle
open Function Set Hat ScalarTerms ScalarPairs ScalarTable
open ScalarJoint (translate)
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y : Space S →+ Space S} {g j : Space S ≃ₗ[ℚ] Space S}
  {I : Type} [Fintype I] {P : Pair (Space S) I}

theorem Motion.formula (hg : Motion D X Y g) (hp : Formula D X Y P) :
    translate g (P false) = P true := by
  obtain ⟨n,R,hr,a,b⟩ := hp
  rw [a,b]
  exact act_observation (L := g.toAddEquiv) (X := X) (Y := X) (X' := Y) (Y' := Y)
    R (hg.fixed hr) hg.maps hg.maps

theorem Motion.limits (h : Match (ambient S) D X Y)
    (hg : Motion D X Y g) (hp : Limits (ambient S) D X Y P) :
    translate g (P false) = P true := by
  let Q : Pair (Space S) I := fun b => if b then translate g (P false) else P false
  have hq : Limits (ambient S) D X Y Q := by
    refine ⟨?_,?_⟩
    · rintro (_|_)
      · exact hp.has false
      exact (hg.forward hp.full).1
    intro ε hε
    obtain ⟨R,hr,d⟩ := hp.approx ε hε
    refine ⟨R,hr,?_⟩
    rintro (_|_)
    · exact d false
    have eq := hg.isometry h.incl h.left hp.full (hr.limits h).full
    rw [hg.formula hr] at eq
    exact eq.trans_lt (d false)
  exact congrFun (hq.unique (ranks S) h hp rfl) true

theorem Motion.implements (h : Match (ambient S) D X Y) (hg : Motion D X Y g) :
    Implements ℚ (ambient S) D X Y g := by
  intro J _ Q hq u
  rw [← hg.limits h hq]
  have inj : Injective (fun v : J → Space S => g ∘ v) :=
    fun _ _ e => funext fun i => g.injective (congrFun e i)
  constructor
  · exact fun a => ⟨u,a,rfl⟩
  rintro ⟨v,hv,e⟩
  exact (inj e) ▸ hv

theorem Motion.unique (h : Match (ambient S) D X Y)
    (hg : Motion D X Y g) (hj : Motion D X Y j)
    {A : Set (I → Space S)} (ha : Full (ambient S) D X A) : translate g A = translate j A := by
  obtain ⟨R,hr,rfl⟩ := (full_iff h).mp ha
  exact (hg.limits h hr).trans (hj.limits h hr).symm

abbrev Diagram (D : Old (Space S)) (X : Space S →+ Space S) (I : Type) :=
  {A : Set (I → Space S) // Full (ambient S) D X A}

def Motion.equiv (hg : Motion D X Y g) (I : Type) [Fintype I] :
    Diagram D X I ≃ Diagram D Y I where
  toFun A := ⟨translate g A.val,hg.forward A.property⟩
  invFun B := ⟨translate g.symm B.val,hg.backward B.property⟩
  left_inv A := Subtype.ext (translate_inverse g.symm A.val)
  right_inv B := Subtype.ext (translate_inverse g B.val)

theorem Motion.equiv_unique (h : Match (ambient S) D X Y)
    (hg : Motion D X Y g) (hj : Motion D X Y j) :
    hg.equiv I = hj.equiv I :=
  Equiv.ext fun A => Subtype.ext (hg.unique h hj A.property)

theorem Motion.equiv_metric (h : Match (ambient S) D X Y)
    (hg : Motion D X Y g) (A B : Diagram D X I) :
    Hat.gap (hg.equiv I A).val (hg.equiv I B).val = Hat.gap A.val B.val :=
  hg.isometry h.incl h.left A.property B.property

#print axioms Motion.limits
#print axioms Motion.implements
#print axioms Motion.unique
#print axioms Motion.equiv_unique
#print axioms Motion.equiv_metric

end Graviterra.ScalarSingle
end

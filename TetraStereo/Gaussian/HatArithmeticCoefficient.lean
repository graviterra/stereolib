import TetraStereo.Gaussian.HatArithmeticNewton
import TetraStereo.Gaussian.ScalarFractions
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Order.Zorn

/-!
# Graviterra — every maximal subfield is a coefficient field

In a commutative local ring of residue characteristic zero whose maximal
ideal consists of nilpotents, every embedded field extends to a maximal
one. Reduction is an isomorphism on any such maximal field. The residue
isomorphism uses no choice of a lift, and the extension need not be unique.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Coefficient

open Function IsLocalRing Polynomial

variable {R : Type} [CommRing R]

def FieldIn (A : Subring R) : Prop :=
  ∀ a ∈ A, a ≠ (0:R) → ∃ b ∈ A, a*b = 1

theorem field_range {F : Type} [Field F] (i : F →+* R) : FieldIn i.range := by
  rintro _ ⟨x,rfl⟩ hx
  have hn : x ≠ 0 := fun h => hx (h.symm ▸ map_zero i)
  exact ⟨i x⁻¹,⟨x⁻¹,rfl⟩,by rw [← map_mul,mul_inv_cancel₀ hn,map_one]⟩

theorem maximal_exists (A : Subring R) (h : FieldIn A) :
    ∃ B : Subring R, A ≤ B ∧ Maximal FieldIn B := by
  apply zorn_le_nonempty₀ {B : Subring R | FieldIn B} _ A h
  intro c hc chain y hy
  refine ⟨sSup c,?_,fun _ hz => le_sSup hz⟩
  intro a ha hn
  obtain ⟨D,hD,haD⟩ := (Subring.mem_sSup_of_directedOn ⟨y,hy⟩ chain.directedOn).mp ha
  obtain ⟨b,hb,he⟩ := (show FieldIn D from hc hD) a haD hn
  exact ⟨b,le_sSup hD hb,he⟩

def fieldStructure [Nontrivial R] {A : Subring R} (h : FieldIn A) : Field A :=
  Field.ofIsUnitOrEqZero fun x => by
    by_cases e : x.val = 0
    · exact Or.inr (Subtype.ext e)
    obtain ⟨y,hy,he⟩ := h x.val x.property e
    exact Or.inl (isUnit_iff_exists_inv.mpr ⟨⟨y,hy⟩,Subtype.ext he⟩)

variable [IsLocalRing R]

theorem reduction_injective (A : Subring R) (h : FieldIn A) :
    Injective ((residue R).comp A.subtype) := by
  letI := fieldStructure h
  exact ((residue R).comp A.subtype).injective

variable [CharZero (ResidueField R)]
  (nil : ∀ x : R, residue R x = 0 → IsNilpotent x)

include nil in
theorem enlarge {F : Type} [Field F] (i : F →+* R) (z : ResidueField R) :
    ∃ B : Subring R, FieldIn B ∧ (∀ a, i a ∈ B) ∧ ∃ y ∈ B, residue R y = z := by
  let j := (residue R).comp i
  letI := j.toAlgebra
  letI : CharZero F := ⟨fun m n h => by
    have e := congrArg j h
    rw [map_natCast,map_natCast] at e
    exact Nat.cast_injective e⟩
  by_cases h : IsAlgebraic F z
  · let p := minpoly F z
    have hp : Irreducible p := minpoly.irreducible h.isIntegral
    letI : Fact (Irreducible p) := ⟨hp⟩
    have hr : aeval z p = 0 := minpoly.aeval F z
    have hd : aeval z p.derivative ≠ 0 := hp.separable.aeval_derivative_ne_zero hr
    have hv : ((p.map i).map (residue R)).eval z = 0 := by
      rw [map_map,eval_map]
      exact hr
    have hd' : ((p.map i).derivative.map (residue R)).eval z ≠ 0 := by
      rw [derivative_map,map_map,eval_map]
      exact hd
    obtain ⟨y,hy,he⟩ := simple_lift nil _ z hv hd'
    have hy' : p.eval₂ i y = 0 := by rw [eval₂_eq_eval_map]; exact he
    let g := AdjoinRoot.lift i y hy'
    exact ⟨g.range,field_range g,fun a => ⟨AdjoinRoot.of p a,AdjoinRoot.lift_of hy'⟩,
      y,⟨AdjoinRoot.root p,AdjoinRoot.lift_root hy'⟩,hy⟩
  obtain ⟨y,hy⟩ := residue_surjective z
  let f := eval₂RingHom i y
  have unit (p : F[X]) (hp : p ≠ 0) : IsUnit (f p) := by
    rw [← residue_ne_zero_iff_isUnit]
    change residue R (p.eval₂ i y) ≠ 0
    rw [hom_eval₂,hy]
    exact fun he => h ⟨p,hp,he⟩
  let g := ScalarFractions.extend f unit
  have ext (p : F[X]) : g (algebraMap F[X] (FractionRing F[X]) p) = p.eval₂ i y :=
    ScalarFractions.extends_base f unit p
  refine ⟨g.range,field_range g,fun a => ⟨_,(ext (C a)).trans (eval₂_C i y)⟩,
    y,⟨_,(ext X).trans (eval₂_X i y)⟩,hy⟩

include nil in
theorem maximal_surjective {A : Subring R} (h : Maximal FieldIn A) :
    Surjective ((residue R).comp A.subtype) := by
  letI := fieldStructure h.1
  intro z
  obtain ⟨B,hB,hAB,y,hy,he⟩ := enlarge nil A.subtype z
  have le : A ≤ B := fun x hx => hAB ⟨x,hx⟩
  exact ⟨⟨y,h.2 hB le hy⟩,he⟩

include nil in
theorem maximal_bijective {A : Subring R} (h : Maximal FieldIn A) :
    Bijective ((residue R).comp A.subtype) :=
  ⟨reduction_injective A h.1,maximal_surjective nil h⟩

include nil in
theorem section_extends {A : Subring R} (h : FieldIn A) :
    ∃ f : ResidueField R →+* R, RightInverse f (residue R) ∧ ∀ a ∈ A, f (residue R a) = a := by
  obtain ⟨B,hB,hm⟩ := maximal_exists A h
  let e := RingEquiv.ofBijective _ (maximal_bijective nil hm)
  exact ⟨B.subtype.comp e.symm.toRingHom,fun z => e.apply_symm_apply z,
    fun a ha => congrArg Subtype.val (e.symm_apply_apply (⟨a,hB ha⟩ : B))⟩

#print axioms maximal_exists
#print axioms enlarge
#print axioms maximal_bijective
#print axioms section_extends

end Graviterra.Hat.Arithmetic.Coefficient

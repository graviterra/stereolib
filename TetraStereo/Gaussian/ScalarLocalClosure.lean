import TetraStereo.Gaussian.ScalarLocalExtension
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Graviterra — the obstruction is closed under algebraic dependence on one point

Through each excluded scalar a passes the relative algebraic closure
of the visible field with a adjoined. Every point of this field is
excluded. This makes no assertion that two different excluded scalars
generate an excluded field together.
-/

noncomputable section
namespace Graviterra.ScalarLocal

open Set Function Hat ScalarTerms ScalarTable Reconstruction
variable {E : Type} [Field E] {a b : E}

def through (B : Subfield E) (a : E) : Subfield E := Subfield.closure (insert a (B : Set E))

theorem through_le {B K : Subfield E} (h : B ≤ K) (ha : a ∈ K) :
    through B a ≤ K := Subfield.closure_le.mpr (insert_subset ha h)

theorem through_point (B : Subfield E) (a : E) : a ∈ through B a :=
  Subfield.subset_closure (mem_insert _ _)

theorem through_base (B : Subfield E) (a : E) : B ≤ through B a :=
  fun _ hb => Subfield.subset_closure (mem_insert_of_mem _ hb)

theorem algebraic_of_mem {K : Subfield E} (ha : a ∈ K) : IsAlgebraic K a :=
  isAlgebraic_algebraMap (⟨a,ha⟩ : K)

theorem ascend {K L : Subfield E} (h : K ≤ L) (ha : IsAlgebraic K a) : IsAlgebraic L a := by
  letI : Algebra K L := (Subfield.inclusion h).toAlgebra
  haveI : IsScalarTower K L E := .of_algebraMap_eq fun _ => rfl
  exact ha.tower_top L

def relative (K : Subfield E) := (algebraicClosure K E).toSubfield

theorem mem_relative {K : Subfield E} : a ∈ relative K ↔ IsAlgebraic K a :=
  mem_algebraicClosure_iff

theorem relative_closed (K : Subfield E) : relative (relative K) = relative K := by
  apply le_antisymm
  · intro x hx
    have hi : x ∈ algebraicClosure (algebraicClosure K E) E := hx
    rw [algebraicClosure.algebraicClosure_eq_bot] at hi
    obtain ⟨y,hy⟩ := IntermediateField.mem_bot.mp hi
    exact hy ▸ (show algebraMap (algebraicClosure K E) E y ∈ relative K from y.property)
  exact fun _ hx => mem_relative.mpr (algebraic_of_mem hx)

variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {f : E →+* AddMonoid.End (Space S)} (H : Context D f)
include H

theorem criterion_field (a : E) : Avoids D (f a) ↔
    ∀ {J : Type} [Fintype J] {Z : Set (J → Space S)} (hz : D.has Z)
      (v : J → Space S), v ∉ Z → Transcendental (field H hz v) a := by
  refine ⟨fun h {_} [_] {_} hz _ hv => avoids_transcendental H hz hv h,?_⟩
  intro h
  apply (criterion H.inside H.linear H.closed).mpr
  intro J _ Z hz v p
  by_contra hv
  exact h hz v hv (algebraic_of_mem ((mem_field H hz a).mpr p))

theorem obstruction {a : E} (ha : ¬ Avoids D (f a)) :
    ∃ K : Subfield E, coefficients f D ≤ K ∧ a ∈ K ∧
      ∀ b, IsAlgebraic K b → ¬ Avoids D (f b) := by
  have h := criterion H.inside H.linear H.closed (X := f a)
  rw [h] at ha
  push Not at ha
  obtain ⟨J,inst,Z,hz,v,p,hv⟩ := ha
  exact ⟨field H hz v,coefficients_le H hz v,p,
    fun _ alg free => avoids_transcendental H hz hv free alg⟩

theorem dependent {a b : E} (ha : ¬ Avoids D (f a))
    (hb : IsAlgebraic (through (coefficients f D) a) b) : ¬ Avoids D (f b) := by
  obtain ⟨K,base,h,obs⟩ := obstruction H ha
  exact obs b (ascend (through_le base h) hb)

theorem description :
    {a | ¬ Avoids D (f a)} =
      ⋃ a : {a | ¬ Avoids D (f a)}, (relative (through (coefficients f D) a.val) : Set E) := by
  ext b
  rw [mem_iUnion]
  exact ⟨fun h => ⟨⟨b,h⟩,mem_relative.mpr (algebraic_of_mem (through_point _ b))⟩,
    fun ⟨a,h⟩ => dependent H a.property (mem_relative.mp h)⟩

#print axioms ascend
#print axioms relative_closed
#print axioms criterion_field
#print axioms obstruction
#print axioms dependent
#print axioms description

end Graviterra.ScalarLocal
end

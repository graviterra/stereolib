import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Field.Rat

/-!
# Graviterra — the common center of an operator family and its commutant

The intersection of a commutant with its own commutant is a canonical
commutative ring. A unit is exactly an operator bijective on vectors,
because the inverse of a bijection commutes with the same tests.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Function Set

variable {V : Type} [AddCommGroup V] [Module ℚ V]

def core (E : Set (Module.End ℚ V)) : Subring (Module.End ℚ V) :=
  Subring.centralizer (E ∪ E.centralizer)

theorem core_mem {E : Set (Module.End ℚ V)} {T : Module.End ℚ V} :
    T ∈ core E ↔ T ∈ E.centralizer ∧ T ∈ E.centralizer.centralizer := by
  change T ∈ (E ∪ E.centralizer).centralizer ↔ _
  rw [centralizer_union]
  rfl

instance coreComm (E : Set (Module.End ℚ V)) : CommRing (core E) :=
  { (core E).toRing with
    mul_comm := by
      intro a b
      apply Subtype.ext
      exact (core_mem.mp b.property).2 a.val (core_mem.mp a.property).1 }

theorem core_unit {E : Set (Module.End ℚ V)} (x : core E) :
    IsUnit x ↔ Bijective x.val := by
  constructor
  · rintro ⟨u,rfl⟩
    have hl : LeftInverse (↑(↑(u⁻¹) : core E) : Module.End ℚ V)
        (↑(↑u : core E) : Module.End ℚ V) := fun a =>
      LinearMap.congr_fun (congrArg (fun y : core E => y.val) u.inv_mul) a
    have hr : RightInverse (↑(↑(u⁻¹) : core E) : Module.End ℚ V)
        (↑(↑u : core E) : Module.End ℚ V) := fun a =>
      LinearMap.congr_fun (congrArg (fun y : core E => y.val) u.mul_inv) a
    exact ⟨hl.injective,hr.surjective⟩
  intro hx
  let e := LinearEquiv.ofBijective x.val hx
  let y : Module.End ℚ V := e.symm.toLinearMap
  have hy (v : V) : x.val (y v) = v := e.apply_symm_apply v
  have hm : y ∈ core E := by
    intro T ht
    apply LinearMap.ext
    intro v
    apply hx.1
    change x.val (T (y v)) = x.val (y (T v))
    have hT : T (x.val (y v)) = x.val (T (y v)) :=
      LinearMap.congr_fun (x.property T ht) (y v)
    rw [← hT,hy,hy]
  exact isUnit_iff_exists_inv.mpr ⟨⟨y,hm⟩,Subtype.ext (LinearMap.ext hy)⟩

#print axioms core_mem
#print axioms core_unit

end Graviterra.Hat.Arithmetic

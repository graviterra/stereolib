import TetraStereo.Gaussian.HatEnd
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Hom
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Graviterra — rational and rational-function actions on arithmetic quotients

The identity of a module is a localization map whenever every denominator
acts bijectively. This extends a ring of operators into a possibly
noncommutative endomorphism ring without assuming the latter is a field.
In particular the rational-function field, represented by Frac(ℤ[X]),
acts with X equal to the given lifted operator.
-/

noncomputable section
namespace Graviterra.Hat

open Function Filter Polynomial
open scoped Topology nonZeroDivisors

variable {R V : Type} [CommRing R] [IsDomain R] [AddCommGroup V]

theorem extend_scalars (F : Type) [Field F] [Algebra R F] [IsFractionRing R F]
    (g : R →+* AddMonoid.End V) (h : ∀ a : R, a ≠ 0 → Bijective (g a)) :
    ∃ f : F →+* AddMonoid.End V, ∀ a : R, f (algebraMap R F a) = g a := by
  letI : Module R V := Module.compHom V g
  let i := (LinearMap.id : V →ₗ[R] V)
  letI : IsLocalizedModule R⁰ i := {
    map_units := fun a => (Module.End.isUnit_iff _).mpr
      (h a.val (mem_nonZeroDivisors_iff_ne_zero.mp a.property))
    surj := fun v => ⟨(v,1),one_smul _ _⟩
    exists_of_eq := fun {x y} he => ⟨1,congrArg (fun v => (1 : R⁰) • v) (show x = y from he)⟩ }
  letI : Module F V := IsLocalizedModule.module R⁰ i
  letI : IsScalarTower R F V := IsLocalizedModule.isScalarTower_module R⁰ i
  exact ⟨Module.toAddMonoidEnd F V,fun a =>
    AddMonoidHom.ext fun v => IsScalarTower.algebraMap_smul F a v⟩

variable (S : System)

def CharZeroDefect : Prop :=
  ∀ a : ℤ, a ≠ 0 → Tendsto (fun n => size (S.V n)
    (a : AddMonoid.End (S.V n)).ker) (along S) (𝓝 0)

lemma regular_int (T : Operators S) (h : Regular S T) : CharZeroDefect S := by
  intro a ha
  have ht := h (C a) (C_ne_zero.mpr ha)
  simpa only [aeval_C,algebraMap_int_eq,Int.coe_castRingHom] using ht

lemma int_bijective (h : CharZeroDefect S) (a : ℤ) (ha : a ≠ 0) :
    Bijective (a : AddMonoid.End (Space S)) := by
  have ht := liftEnd_bijective S (fun n => (a : AddMonoid.End (S.V n))) (h a ha)
  have he : liftEnd S (fun n => (a : AddMonoid.End (S.V n))) =
      (a : AddMonoid.End (Space S)) := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨f,rfl⟩ := onto S x
    exact map_zsmul (realize S) a f
  rwa [he] at ht

def rational (h : CharZeroDefect S) : Module ℚ (Space S) :=
  Module.compHom (Space S) (extend_scalars ℚ (Int.castRingHom (AddMonoid.End (Space S)))
    (int_bijective S h)).choose

theorem rational_functions (T : Operators S) (h : Regular S T) :
    ∃ f : RatFunc ℤ →+* AddMonoid.End (Space S),
      ∀ p : ℤ[X], f (algebraMap ℤ[X] (RatFunc ℤ) p) = aeval (liftEnd S T) p :=
  extend_scalars (R := ℤ[X]) (V := Space S) (RatFunc ℤ)
    (aeval (R := ℤ) (liftEnd S T)).toRingHom (regular_bijective S T h)

def fieldAction (T : Operators S) (h : Regular S T) :
    RatFunc ℤ →+* AddMonoid.End (Space S) := (rational_functions S T h).choose

lemma fieldAction_poly (T : Operators S) (h : Regular S T) (p : ℤ[X]) :
    fieldAction S T h (algebraMap ℤ[X] (RatFunc ℤ) p) = aeval (liftEnd S T) p :=
  (rational_functions S T h).choose_spec p

lemma fieldAction_X (T : Operators S) (h : Regular S T) :
    fieldAction S T h RatFunc.X = liftEnd S T := by
  rw [← RatFunc.algebraMap_X,fieldAction_poly,aeval_X]

def functionModule (T : Operators S) (h : Regular S T) : Module (RatFunc ℤ) (Space S) :=
  Module.compHom (Space S) (fieldAction S T h)

theorem scalar_X (T : Operators S) (h : Regular S T) (x : Space S) :
    letI := functionModule S T h
    (RatFunc.X : RatFunc ℤ) • x = liftEnd S T x :=
  DFunLike.congr_fun (fieldAction_X S T h) x

#print axioms extend_scalars
#print axioms regular_int
#print axioms int_bijective
#print axioms rational
#print axioms rational_functions
#print axioms fieldAction_X
#print axioms scalar_X

end Graviterra.Hat

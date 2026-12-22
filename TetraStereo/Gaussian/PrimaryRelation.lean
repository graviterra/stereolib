import TetraStereo.Gaussian.PrimaryPasting
import TetraStereo.Gaussian.PrimaryGeneric

/-!
# Graviterra — every single linear relation is a projected comparison

The source is the relation itself, the pencil reads its answer minus
the named operator on its input, and the visible output is the final
projection. Only the effect on the input coordinates is needed to turn
an ambient action into this comparison.
-/

noncomputable section
namespace Graviterra.Primary.Wire
open LinearMap Chain
variable {K P V : Type*} [Field K] [AddCommGroup P] [Module K P]
  [AddCommGroup V] [Module K V] {h : ℕ}

def question (K P V : Type*) [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] (h : ℕ) : Bundle h P V →ₗ[K] (Fin h → P) :=
  (LinearMap.fst K _ _).comp (LinearMap.fst K _ _)

def answer (K P V : Type*) [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] (h : ℕ) : Bundle h P V →ₗ[K] (Fin h → P) :=
  (LinearMap.snd K _ _).comp (LinearMap.fst K _ _)

def visible (K P V : Type*) [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] (h : ℕ) : Bundle h P V →ₗ[K] V :=
  LinearMap.snd K _ _

def extendsInput (A : Module.End K P) (T : Module.End K (Bundle h P V)) :=
  ∀ z, question K P V h (T z) = probe A (question K P V h z)

theorem as_comparison (M : Relation K P V h) {A : Module.End K P}
    {T : Module.End K (Bundle h P V)} (act : extendsInput A T) :
    run M A = (roots (answer K P V h) (question K P V h) T M).map (visible K P V h) := by
  ext y
  rw [mem_run]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨((x,probe A x),y),⟨hx,mem_ker.mpr ?_⟩,rfl⟩
    rw [tested,sub_apply,comp_apply,act,sub_eq_zero]
    rfl
  rintro ⟨⟨⟨x,u⟩,v⟩,hz,rfl⟩
  have e := mem_ker.mp hz.2
  rw [tested,sub_apply,comp_apply,act,sub_eq_zero] at e
  change u = probe A x at e
  subst u
  exact ⟨x,hz.1⟩

end Graviterra.Primary.Wire

#print axioms Graviterra.Primary.Wire.as_comparison

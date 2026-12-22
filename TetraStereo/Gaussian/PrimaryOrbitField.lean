import TetraStereo.Gaussian.PrimaryGeneric
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Graviterra — independent coefficients on a literal residual summand

Assume a field acts on a nonzero residual summand with a distinguished
element acting as the given operator. Freeness for polynomial kernels
forces that element to be transcendental. The list of its first n+1
powers is independent, and the action of this list is the actual orbit.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open LinearMap Polynomial Companion
variable {K F V : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module K V] {T : Module.End K V} {G : Submodule K V}

/-- A representation on G. There is no faithfulness assumption. -/
structure OrbitField (T : Module.End K V) (G : Submodule K V) (F : Type*) [Field F]
    [Algebra K F] where
  t : F
  rep : F →ₐ[K] Module.End K G
  acts : ∀ y : G, (rep t y).val = T y.val
  nonzero : G ≠ ⊥
  free : ∀ p : K[X], p ≠ 0 → Disjoint G (ker (aeval T p))

namespace OrbitField
variable (D : OrbitField T G F)

theorem powers (k : ℕ) (x : G) : (D.rep (D.t^k) x).val = (T^k) x.val := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',map_mul,Module.End.mul_apply,D.acts,ih,pow_succ',Module.End.mul_apply]

theorem evaluation (p : K[X]) (x : G) :
    (D.rep (aeval D.t p) x).val = aeval T p x.val := by
  rw [aeval_eq_sum_range,aeval_eq_sum_range]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,D.powers]

theorem transcendental : Transcendental K D.t := by
  intro h
  obtain ⟨p,hp,he⟩ := h
  apply D.nonzero
  apply bot_unique
  intro x hx
  have z := D.evaluation p ⟨x,hx⟩
  rw [he,map_zero,zero_apply] at z
  exact (disjoint_iff.mp (D.free p hp)).le ⟨hx,mem_ker.mpr z.symm⟩

def coeff (n : ℕ) (i : Fin (n+1)) := D.t ^ i.val

theorem independent (n : ℕ) : LinearIndependent K (D.coeff n) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let p : K[X] := ∑ j, g j • X ^ j.val
  have hp : aeval D.t p = 0 := by
    simpa only [p,map_sum,map_smul,map_pow,aeval_X,coeff] using hg
  have pe : p = 0 := transcendental_iff_injective.mp D.transcendental (hp.trans (map_zero _).symm)
  have c := congrArg (fun q : K[X] => q.coeff i.val) pe
  simpa [p,coeff_smul,coeff_X_pow,Fin.val_inj] using c

theorem orbit_eq (n : ℕ) (x : G) :
    orbit T n x.val = fun i => (D.rep (D.coeff n i) x).val :=
  funext fun i => (D.powers i.val x).symm

end OrbitField
end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.OrbitField.transcendental
#print axioms Graviterra.Primary.Chain.OrbitField.independent
#print axioms Graviterra.Primary.Chain.OrbitField.orbit_eq

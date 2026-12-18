import TetraStereo.Combinatorics.UniversalMolClarSixCurveVisit

/-! # Every polynomial of degree below the code dimension occurs on a minimal product curve
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {V J : Type*} [AddCommGroup V] [Module ℂ V]
  {A : V →ₗ[ℂ] Family J} {L : List J} {R : J → Dial} {n : ℕ}

theorem Reads.injective (s : Reads R A) : Function.Injective ((restrict R).comp A) :=
  fun _ _ h => s.detect (congrFun h)

theorem Reads.lower (s : Reads R A) (d : L.Nodup) (h : ∀ x, Multi L (A x)) :
    Module.finrank ℂ V ≤ cost L R + 1 :=
  cost_floor s.injective fun x => low_cost d (h x) R

variable [FiniteDimensional ℂ V]

theorem segre_exact (d : L.Nodup) (h : ∀ x, Multi L (A x)) (i : Function.Injective A)
    (q : Module.finrank ℂ V = n) (p : 0 < n) :
    ∃ R : J → Dial, cost L R + 1 = n ∧ Reads R A ∧
      (∀ t : Fin n → ℂ, Function.Injective t →
        Function.Bijective (visit ((restrict R).comp A) t)) ∧
      (∀ f, Low f n → ∃ x, restrict R (A x) = f) := by
  obtain ⟨R,w,s,b⟩ := segre d (q.symm ▸ p) h i
  have u := s.lower d h
  rw [q] at b
  exact ⟨R,by omega,s,fun _ t => visit_bij s.injective b q t,
    fun _ t => realize s.injective b q t⟩

variable [Fintype J]

theorem exact_curve {F : V →ₗ[ℂ] Vector J} (i : Function.Injective F)
    (q : Module.finrank ℂ V = n) (p : 2 ≤ n) :
    ∃ R : J → Dial, cost univ.toList R + 1 = n ∧
      Reads R ((response J).comp F) ∧ Recovers R F n ∧
      (∀ t : Fin n → ℂ, Function.Injective t →
        Function.Bijective (visit ((restrict R).comp ((response J).comp F)) t)) ∧
      (∀ f, Low f n → ∃ x, restrict R (response J (F x)) = f) := by
  obtain ⟨R,w,s,y,z⟩ := segre_exact (A := (response J).comp F) univ.nodup_toList
    (fun x => response_multi (F x)) ((response_inj J).comp i) q (by omega)
  exact ⟨R,w,s,from_curve p s (fun x => low univ.nodup_toList (response_multi (F x))
    (by omega)),y,z⟩

assert_kernel_only Reads.lower
assert_kernel_only segre_exact
assert_kernel_only exact_curve
end
end TetraStereo.Clar.Six.Curve

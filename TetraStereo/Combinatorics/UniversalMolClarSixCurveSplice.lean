import TetraStereo.Combinatorics.UniversalMolClarSixCurveLow

/-! # Restore a lost kernel at the cost of one degree per lost dimension
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}

def weight (F : V →ₗ[ℂ] ℂ → ℂ) (T : Finset ℕ) : V →ₗ[ℂ] ℂ → ℂ :=
  LinearMap.pi fun z => (D T).eval z • (LinearMap.proj z).comp F

theorem weighted (F : V →ₗ[ℂ] ℂ → ℂ) (T : Finset ℕ) (x : V) (z : ℂ) :
    weight F T x z = (D T).eval z * F x z := rfl

variable [FiniteDimensional ℂ V]

theorem splice (F G : V →ₗ[ℂ] ℂ → ℂ) (K : Submodule ℂ V)
    (f : ∀ x, Low (F x) n) (g : ∀ x, Low (G x) n)
    (h : ∀ x, (∀ z, F x z = 0) → x ∈ K)
    (u : ∀ x ∈ K, (∀ z, G x z = 0) → x = 0) :
    ∃ T : Finset ℕ, T.card ≤ Module.finrank ℂ K ∧ ∃ t : ℕ, 0 < t ∧
      ∀ x, (∀ z, (t : ℂ) * (D T).eval z * F x z + G x z = 0) → x = 0 := by
  obtain ⟨T,c,p⟩ := sample_kernel K (knot G) fun x m a => u x m ((g x).naturals a)
  let U := silent G T
  let A := (weight F T).comp U.subtype
  let B := G.comp U.subtype
  have i : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    have k : (x : V) ∈ K := h x ((f x).cancel (T := T) (fun z => congrFun e z))
    exact Subtype.ext (p _ k x.property)
  obtain ⟨t,m,b⟩ := pencil i B
  refine ⟨T,c,t,m,?_⟩
  intro x v
  have w : x ∈ U := by
    intro j a
    simpa [root_at a] using v j
  let y : U := ⟨x,w⟩
  have e : ((t : ℂ) • A + B) y = 0 := by
    funext z
    change (t : ℂ) * ((D T).eval z * F x z) + G x z = 0
    rw [←mul_assoc,v]
  exact congrArg Subtype.val (b (e.trans (map_zero _).symm))

assert_kernel_only splice
end
end TetraStereo.Clar.Six.Curve

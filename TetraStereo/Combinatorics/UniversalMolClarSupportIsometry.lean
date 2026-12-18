import TetraStereo.Combinatorics.UniversalMolClarSupportGap

/-! # Unitary changes of the physical spin basis

The tensor power of a one-spin unitary is a surjective complex-linear
isometry on all amplitudes.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {U : Obs Bool}

def turn (U : Obs Bool) : (Spin V → ℂ) →ₗ[ℂ] (Spin V → ℂ) where
  toFun f := lift (power V U) f
  map_add' f g := by funext x;simp [lift,add_mul,sum_add_distrib]
  map_smul' z f := by funext x;simp [lift,mul_sum,mul_assoc]

theorem turn_apply (U : Obs Bool) (f : Spin V → ℂ) (x : Spin V) :
    turn U f x = ∑ y, f y * power V U y x := rfl

theorem power_orthogonal (h : Ortho U 1) (x y : Spin V) :
    ∑ z, power V U x z * conj (power V U y z) = if x = y then 1 else 0 := by
  have a : Ortho (power V U) 1 := by simpa using ortho_power (J := V) h
  have b := congrFun (congrFun a.2 y) x
  rw [pull,form_eye,scaled,one_mul,eye] at b
  simpa only [mul_comm,eq_comm] using b

theorem turn_pair (h : Ortho U 1) (f g : Spin V → ℂ) :
    pairing (turn U f) (turn U g) = pairing f g := by
  simp only [pairing,turn_apply,sum_mul,map_sum,map_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,sum_eq_single_of_mem x (mem_univ _)]
  · have t := power_orthogonal h x x
    rw [if_pos rfl] at t
    calc
      _ = f x * conj (g x) * ∑ z, power V U x z * conj (power V U x z) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [t,mul_one]
  intro y _ n
  calc
    _ = f y * conj (g x) * ∑ z, power V U y z * conj (power V U x z) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [power_orthogonal h y x,if_neg n,mul_zero]

theorem turn_mass (h : Ortho U 1) (f : Spin V → ℂ) :
    mass (turn U f) = mass f := by
  apply Complex.ofReal_injective
  rw [← pair_self,← pair_self,turn_pair h]

theorem turn_injective (h : Ortho U 1) : Function.Injective (turn (V := V) U) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f e
  apply mass_zero
  rw [← turn_mass h f,e]
  simp [mass]

theorem turn_surjective (h : Ortho U 1) : Function.Surjective (turn (V := V) U) :=
  LinearMap.surjective_of_injective (turn_injective h)

assert_kernel_only turn_pair
assert_kernel_only turn_mass
assert_kernel_only turn_surjective
end
end TetraStereo.Clar.Support

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TetraStereo.Combinatorics.UniversalMolClarSupportLadders

/-! # The central level and its first excited neighbor

The two-step map raising after lowering is invertible on the level
with magnetization two. Inverting there extracts the component of a
balanced array perpendicular to the joint ladder kernel.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [Fintype V]
  {f g : Spin V → ℂ} {n : ℤ}

def stratum (V : Type*) [Fintype V] (n : ℤ) : Submodule ℂ (Spin V → ℂ) where
  carrier := {f | ∀ x, level x ≠ n → f x = 0}
  add_mem' := fun p q x h => by rw [Pi.add_apply,p x h,q x h,add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun _ _ h x e => by rw [Pi.smul_apply,h x e,smul_zero]

theorem on_level (h : f ∈ stratum V n) (x : Spin V) (e : level x ≠ n) : f x = 0 :=
  h x e

variable [DecidableEq V]

theorem ladder_moves (u : Bool) (h : f ∈ stratum V n) :
    ladder u f ∈ stratum V (n + if u then -2 else 2) := by
  intro x e
  rw [ladder_apply]
  apply sum_eq_zero
  intro i _
  by_cases t : x i = u
  · rw [if_pos t]
    apply on_level h
    rw [level_flip,t]
    cases u <;> simp at e ⊢ <;> omega
  · rw [if_neg t]

theorem stratum_diff (h : f ∈ stratum V n) :
    mass (ladder true f) - mass (ladder false f) = (n : ℝ) * mass f := by
  rw [ladder_mass,mass,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases e : level x = n
  · rw [e]
  simp [on_level h x e]

theorem mass_zero (h : mass f = 0) : f = 0 := by
  have k := (sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg (f x))).mp h
  exact funext fun x => Complex.normSq_eq_zero.mp (k x (mem_univ _))

theorem double_cost (f g : Spin V → ℂ) :
    mass (f - (g+g)) = mass f + 4 * mass g - 4 * (pairing f g).re := by
  simp only [mass,pairing,Complex.re_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [Pi.sub_apply,Pi.add_apply,Complex.normSq_sub,← two_mul,Complex.normSq_mul]
  norm_num
  ring

theorem upper_gap (h : f ∈ stratum V 2) :
    2 * mass f ≤ mass (ladder true f) := by
  have e := stratum_diff h
  norm_num at e
  linarith [mass_nonneg (ladder false f)]

theorem upper_gap_two (h : f ∈ stratum V 2) :
    2 * mass (ladder true f) ≤ mass (ladder false (ladder true f)) := by
  have e := mass_nonneg (ladder false (ladder true f) - (f+f))
  rw [double_cost,ladder_adjoint] at e
  change 0 ≤ _ + _ - 4 * (pairing (ladder true f) (ladder true f)).re at e
  rw [pair_self,Complex.ofReal_re] at e
  linarith [upper_gap h]

theorem upper_inverse (h : f ∈ stratum V 2) :
    ∃ w ∈ stratum V 2, ladder false (ladder true w) = f := by
  let a : (Spin V → ℂ) →ₗ[ℂ] (Spin V → ℂ) := (ladder false).comp (ladder true)
  have sub : ∀ g ∈ stratum V 2, a g ∈ stratum V 2 :=
    fun g hg => ladder_moves false (ladder_moves true hg)
  have inj : Function.Injective (a.restrict sub) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro g m
    have e : ladder false (ladder true g.val) = 0 := congrArg Subtype.val m
    have t := upper_gap_two g.property
    rw [e,show mass (0 : Spin V → ℂ) = 0 by simp [mass]] at t
    exact Subtype.ext (mass_zero (by linarith [upper_gap g.property,mass_nonneg g.val]))
  obtain ⟨w,e⟩ := LinearMap.surjective_of_injective inj ⟨f,h⟩
  exact ⟨w,w.property,congrArg Subtype.val e⟩

def Ground (g : Spin V → ℂ) := ladder false g = 0 ∧ ladder true g = 0

theorem Ground.central (h : Ground g) : g ∈ stratum V 0 := by
  intro x n
  have e := ladder_comm g x
  rw [h.1,h.2,map_zero,map_zero,Pi.zero_apply,sub_zero,← level_cast] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (Int.cast_ne_zero.mpr n)

theorem central_split (h : f ∈ stratum V 0) :
    ∃ y, Ground y ∧ 2 * mass (f-y) ≤ mass (ladder false f) ∧
      ∀ z, Ground z → pairing (f-y) z = 0 := by
  have a : ladder false f ∈ stratum V 2 := ladder_moves false h
  obtain ⟨w,p,e⟩ := upper_inverse a
  let y := f - ladder true w
  have b : y ∈ stratum V 0 := Submodule.sub_mem _ h (ladder_moves true p)
  have u : ladder false y = 0 := by unfold y;rw [map_sub,e,sub_self]
  have v : ladder true y = 0 := by
    have z := stratum_diff b
    rw [u] at z
    exact mass_zero (by simpa [mass] using z)
  have t : f-y = ladder true w := sub_sub_cancel _ _
  refine ⟨y,⟨u,v⟩,?_,?_⟩
  · rw [t,← e]
    exact upper_gap_two p
  · intro z q
    rw [t,ladder_adjoint,show ladder (!true) z = 0 from q.1]
    simp [pairing]

assert_kernel_only upper_inverse
assert_kernel_only central_split
end
end TetraStereo.Clar.Support

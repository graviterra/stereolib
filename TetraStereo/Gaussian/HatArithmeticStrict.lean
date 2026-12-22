import TetraStereo.Gaussian.HatGaussian
import TetraStereo.Gaussian.HatFunctions

/-!
# Graviterra — lifted integral endomorphisms form a proper subset

At every finite dyadic stage the map x ↦ x - 2 T x is injective. The
same holds on the function-space quotient, so no lifted endomorphism
can agree with division by two. Its graph is nevertheless arithmetic.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Set

theorem finite_gap {A : Type} [AddCommGroup A] (N : ℕ)
    (hk : ∀ a : A, (2^N : ℕ) • a = 0) (T : AddMonoid.End A) :
    Function.Injective (1 - (T + T) : AddMonoid.End A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : x = T x + T x := sub_eq_zero.mp hx
  have hd (j : ℕ) : ∃ y : A, x = (2^j : ℕ) • y := by
    induction j with
    | zero => exact ⟨x,by rw [pow_zero,one_smul]⟩
    | succ j ih =>
      obtain ⟨y,hy⟩ := ih
      refine ⟨T y,he.trans ?_⟩
      rw [hy,map_nsmul,pow_succ,mul_smul,two_smul,smul_add]
  obtain ⟨y,hy⟩ := hd N
  exact hy.trans (hk y)

variable (S : System)

theorem gap (hk : ∀ n, ∃ N : ℕ, ∀ a : S.V n, (2^N : ℕ) • a = 0) (T : Operators S) :
    Function.Bijective (1 - (liftEnd S T + liftEnd S T) : AddMonoid.End (Space S)) := by
  have hb : Function.Bijective (liftEnd S (1 - (T + T))) := by
    apply liftEnd_bijective
    refine tendsto_const_nhds.congr fun n => ?_
    obtain ⟨N,hN⟩ := hk n
    change (0 : ℝ) = size (S.V n) ↥(1 - (T n + T n) : AddMonoid.End (S.V n)).ker
    rw [(AddMonoidHom.ker_eq_bot_iff _).mpr (finite_gap N hN (T n))]
    simp [size]
  rwa [map_sub,map_one,map_add] at hb

variable [Module ℚ (Space S)]

def halve : Module.End ℚ (Space S) := (2 : ℚ)⁻¹ • LinearMap.id

theorem half_named : halve S ∈ graphs S := named_rat S _

theorem half_not_lifted (hk : ∀ n, ∃ N : ℕ, ∀ a : S.V n, (2^N : ℕ) • a = 0) :
    halve S ∉ lifts S := by
  letI := space_nontrivial S
  rintro ⟨T,hT⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : Space S)
  have h : liftEnd S T x = (2 : ℚ)⁻¹ • x := LinearMap.congr_fun hT x
  apply hx
  apply (gap S hk T).1
  rw [map_zero]
  change x - (liftEnd S T x + liftEnd S T x) = 0
  rw [h,← two_smul ℚ,smul_smul,mul_inv_cancel₀ (by decide),one_smul,sub_self]

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)

theorem gaussian_strict :
    let G := Shear.gaussian I u hu
    letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
    halve G ∈ (lifts G).centralizer.centralizer ∧ halve G ∉ lifts G ∧
      lifts G ⊂ (lifts G).centralizer.centralizer := by
  let G := Shear.gaussian I u hu
  letI := rational G (regular_int G (Shear.stageShear I u hu) (Shear.regular I u hu))
  have hk : ∀ n, ∃ N : ℕ, ∀ a : G.V n, (2^N : ℕ) • a = 0 :=
    fun n => ⟨_,((stage_presented (Shear.depth n) (Shear.slots n)).power I).killed⟩
  have hn := half_not_lifted G hk
  change halve G ∈ (lifts G).centralizer.centralizer ∧ halve G ∉ lifts G ∧
    lifts G ⊂ (lifts G).centralizer.centralizer
  rw [(bicommutant G (gaussian_presented I u hu)).2.2]
  exact ⟨half_named G,hn,lifts_subset G,fun h => hn (h (half_named G))⟩

#print axioms finite_gap
#print axioms gap
#print axioms half_not_lifted
#print axioms gaussian_strict

end Graviterra.Hat.Arithmetic

import TetraStereo.Combinatorics.UniversalMolClarXYZScore

/-! # Unbiased coefficients without learning the full outcome law -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Quantum Inertia Product
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}

def channel (c : Chart E) : (Pair E → ℂ) →ₗ[ℂ] (Bits I → ℂ) :=
  LinearMap.pi (Protocol.test (scheme c))

theorem mono (c : Chart E) : Function.Injective (channel c) := by
  intro x y h
  apply sub_eq_zero.mp
  apply separates c
  intro z
  change channel c (x - y) z = 0
  rw [map_sub,h,sub_self];rfl

theorem duality (c : Chart E) (d : Pair E) :
    ∃ w : Bits I → ℂ, (∀ z, ‖w z‖ ≤ strength c (distance c d.1 d.2)) ∧
    ∀ x, (∑ z, w z * channel c x z) = x d := by
  let t := strength c (distance c d.1 d.2)
  let B : (Pair E → ℂ) →ₗ[ℝ] ℝ :=
    Complex.reLm.comp (LinearMap.proj d)
  have p : 0 ≤ t := by unfold t strength; positivity
  have h (x : Pair E → ℂ) :
      B x ≤ t * mass ((channel c).restrictScalars ℝ x) :=
    (Complex.re_le_norm (x d)).trans (match_bound c x d)
  obtain ⟨g,b,l⟩ := extend _ (mono c) B p h
  have r (x : Pair E → ℂ) : (∑ z, score g z * channel c x z).re = (x d).re :=
    (score_sum g _).trans (b x)
  refine ⟨score g,score_bound g l,fun x => Complex.ext (r x) ?_⟩
  have y := r (Complex.I • x)
  rw [map_smul] at y
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ Complex.I,←mul_sum,
    Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_inj] at y
  exact y

theorem decoder (c : Chart E) (d : Pair E) :
    ∃ w : Bits I → ℂ, (∀ z, ‖w z‖ ≤ strength c (distance c d.1 d.2)) ∧
    ∀ {r : ℕ} (V : Ens (Drawing E) r),
      (∑ z, (frequency c (encode (code E) V) z : ℂ) * w z) = gram V d.2 d.1 := by
  obtain ⟨w,h,k⟩ := duality c d
  refine ⟨w,h,fun V => (sum_congr rfl fun z _ => ?_).trans (k (vectorize (gram V)))⟩
  change _ = w z * Protocol.test (scheme c) z (vectorize (gram V))
  rw [Protocol.test,observation,Protocol.frequency_eq,mul_comm]

assert_kernel_only duality
assert_kernel_only decoder
end
end TetraStereo.Clar.XYZ

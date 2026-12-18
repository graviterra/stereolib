import TetraStereo.Combinatorics.UniversalMolClarSixFrameAxis

/-! # From an undetected coprime pair to a real plane
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Complex Bethe
variable {P Q : ℂ[X]} {S : Finset ℂ} {m : ℕ}

def cosine (P : ℂ[X]) := P + mate P

def sine (P : ℂ[X]) := C I * (P - mate P)

theorem cosine_real (P : ℂ[X]) : Reflect (cosine P) := by
  intro z
  simp [cosine,mate_eval,add_comm]

theorem sine_real (P : ℂ[X]) : Reflect (sine P) := by
  intro z
  simp [sine,mate_eval]
  ring

theorem cosine_degree (P : ℂ[X]) : (cosine P).natDegree ≤ P.natDegree :=
  (natDegree_add_le _ _).trans (max_le le_rfl (mate_degree P))

theorem sine_degree (P : ℂ[X]) : (sine P).natDegree ≤ P.natDegree :=
  (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le le_rfl (mate_degree P)))

theorem minor_mirror {a : ℂ} (u : mate P = C a * Q) (i j : ℕ) :
    minor (cosine P) (sine P) i j = -(2*I*a) * minor P Q i j := by
  simp only [minor,cosine,sine,u,coeff_add,coeff_sub,coeff_C_mul]
  ring

theorem secant_mirror {a : ℂ} (u : mate P = C a * Q) (z w : ℂ) :
    secant (cosine P) (sine P) z w = -(2*I*a) * secant P Q z w := by
  simp only [secant,cosine,sine,u,eval_add,eval_sub,eval_mul,eval_C]
  ring

theorem RealSection.detect (h : RealSection m S) (f : Free P Q)
    (e : Curve.axis P = Curve.axis Q) (c : IsCoprime P Q) (p : P.natDegree ≤ m) :
    ¬Silent P Q S := by
  obtain ⟨a,u⟩ := f.coprime_mirror c e
  have w : a ≠ 0 := fun b => mate_live f.nonzero.1 (by rw [u,b,map_zero,zero_mul])
  obtain ⟨i,j,g⟩ := f
  have b : Free (cosine P) (sine P) := by
    refine ⟨i,j,?_⟩
    rw [minor_mirror u]
    simp [w,g]
  intro s
  refine h _ _ ((cosine_degree P).trans p) ((sine_degree P).trans p)
    (cosine_real P) (sine_real P) b (fun z l => ?_)
  rw [secant_mirror u,s _ l,mul_zero]

assert_kernel_only RealSection.detect
end
end TetraStereo.Clar.Six.Frame

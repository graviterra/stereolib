import TetraStereo.Combinatorics.UniversalMolClarSixPureExpansion

/-! # Moving density equality through the normalized matching expansion

Isolation of a drawing supplies one physical row on which every
synthesis recovers exactly that coefficient times a fixed nonzero
factor. The test works on off-diagonal entries too.
-/
namespace TetraStereo.Clar.Six.Pure
open Finset Matching Quantum Inertia Support
open scoped Classical ComplexConjugate
noncomputable section

variable {I H : Type*} {r s : ℕ}

def coefficients (b : Fin r → H → ℂ) : Ens H r := fun p i => b i p

theorem Balanced.matrix {a : H → ℂ} {b : Fin r → H → ℂ} (h : Balanced a b)
    (e : ∀ p q, gap a b p q = 0) :
    gram (vector a) = gram (coefficients b) := by
  funext p q
  simp only [gram,vector,Fintype.sum_unique,coefficients]
  by_cases n : a p = 0
  · simp [h.inactive n,n]
  apply mul_left_cancel₀ n
  rw [mul_sum]
  have f (i) : a p * (conj (b i p) * b i q) = a q * square (b i p) := by
    rw [mul_left_comm,h.factor (e p q),square]
    ring
  simp only [f,←mul_sum,h.mass]
  rw [square]
  ring

variable [Fintype I] {E : I → I → Prop}
  {a : Fin r → Coeff E} {b : Fin s → Coeff E} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

theorem Uses.gram_formula (h : Uses A a) (x y : Bits I) :
    gram A x y = ∑ p, ∑ q, gram (coefficients a) p q *
      (conj (Bonds.bond p.val x) * Bonds.bond q.val y) := by
  have f (i : Fin r) (t : Bits I) : A t i = synthesize (a i) t := congrFun (h i).symm t
  simp only [gram,f,synthesize,map_sum,map_mul,coefficients,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun i _ => by ring

theorem isolate (c : Chart E) (p : Drawing E) :
    ∃ x D, D ≠ 0 ∧ ∀ t : Coeff E, synthesize t x = D * t p := by
  obtain ⟨y,h⟩ := isolate_value c p
  refine ⟨Bonds.flipped y,Dimer.d^Fintype.card I * Bonds.signed y,?_,?_⟩
  · exact mul_ne_zero (pow_ne_zero _ Dimer.d_ne)
      (left_ne_zero_of_mul (by rw [sign_cancel];exact one_ne_zero))
  intro t
  rw [synthesize_eq,Pi.smul_apply,smul_eq_mul,convert_apply,flipped_twice,h,sign_flip,mul_assoc]

theorem gram_iff (c : Chart E) (x : Uses A a) (y : Uses B b) :
    gram A = gram B ↔ gram (coefficients a) = gram (coefficients b) := by
  constructor
  · intro e
    funext p q
    obtain ⟨u,K,n,s⟩ := isolate c p
    obtain ⟨v,L,m,t⟩ := isolate c q
    have test {r : ℕ} {D : Ens (Bits I) r} {k : Fin r → Coeff E} (h : Uses D k) :
        gram D u v = conj K * L * gram (coefficients k) p q := by
      rw [gram,gram,mul_sum]
      apply sum_congr rfl
      intro i _
      have f (z : Bits I) : D z i = synthesize (k i) z := congrFun (h i).symm z
      rw [f,f,s,t,map_mul,mul_mul_mul_comm]
      rfl
    apply mul_left_cancel₀ (mul_ne_zero ((map_ne_zero (conj : ℂ →+* ℂ)).mpr n) m)
    rw [←test x,←test y,e]
  intro e
  funext p q
  rw [x.gram_formula,y.gram_formula,e]

assert_kernel_only Balanced.matrix
assert_kernel_only gram_iff
end
end TetraStereo.Clar.Six.Pure

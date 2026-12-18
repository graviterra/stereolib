import TetraStereo.Combinatorics.UniversalMolClarMirrorBasis
import TetraStereo.Combinatorics.UniversalMolClarFourAtoms

/-! # Impossibility on the span of any two different drawings -/
namespace TetraStereo.Clar.Mirror
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section
open Product Matching Support
variable {I : Type*} [Fintype I] {E : I → I → Prop} {W T : Setting I}

theorem nonzero (c : Chart E) {f : Drawing E → ℂ} (n : f ≠ 0) : lift (code E) f ≠ 0 := by
  intro h
  have eq : encode (code E) (vector f) = encode (code E) (vector 0) := by
    change vector (lift (code E) f) = vector (lift (code E) 0)
    funext i j
    rw [h];simp [vector,lift]
  have g := congrArg gram eq
  rw [state_encode,state_encode] at g
  have t := Four.extend_inj c (a₁ := gram (vector f)) (a₂ := gram (vector 0)) g
  apply n
  funext i
  have e := congrFun (congrFun t i) i
  simpa [gram,vector] using e

theorem drawn (f : Drawing E → ℂ) : Drawn E (vector (lift (code E) f)) :=
  encode_iff.mpr ⟨vector f,rfl⟩

theorem on_line (P Q : Drawing E) (a b : ℂ) :
    lift (code E) (a • Four.delta P + b • Four.delta Q) =
      a • code E P + b • code E Q := by
  funext x
  simp [lift,Four.delta,add_mul,ite_mul,mul_ite,sum_add_distrib]

theorem lower (c : Chart E) {P Q : Drawing E} (n : P ≠ Q)
    (w : Product.Basis W) (t : Product.Basis T) :
    ∃ x y, Drawn E (vector x) ∧ energy (vector x) = 1 ∧ energy (vector y) = 1 ∧
      gram (vector x) ≠ gram (vector y) ∧ form y x eye = 0 ∧
      Agrees W (vector x) (vector y) ∧ Agrees T (vector x) (vector y) ∧
      ∃ a b : ℂ, x = a • code E P + b • code E Q := by
  have ng : code E Q ≠ 0 := by
    have g := nonzero c (f := Four.delta Q) (by
      intro h
      have e := congrFun h Q
      simp [Four.delta] at e)
    have l : lift (code E) (Four.delta Q) = code E Q := by
      funext x; simp [lift,Four.delta,ite_mul]
    rwa [l] at g
  have ne (t : ℂ) : code E P + t • code E Q ≠ 0 := by
    have e : (1 : ℂ) • Four.delta P + t • Four.delta Q ≠ 0 := by
      intro h
      have l := congrFun h P
      simp [Four.delta,n] at l
    have l := nonzero c e
    rwa [on_line,one_smul] at l
  obtain ⟨x,y,m,k,d,o,r,s,f⟩ := two w t _ _ ng ne
  refine ⟨x,y,?_,m,k,d,o,r,s,f⟩
  obtain ⟨a,b,e⟩ := f
  rw [e,←on_line]
  exact drawn _

assert_kernel_only nonzero
assert_kernel_only lower
end
end TetraStereo.Clar.Mirror

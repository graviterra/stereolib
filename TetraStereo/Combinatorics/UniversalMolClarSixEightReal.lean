import TetraStereo.Combinatorics.UniversalMolClarSixEightScale

/-! # Reflection descent with both reduced rows real
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {P Q H A B : ℂ[X]} {m : ℕ}

theorem factor_self (c : IsCoprime P Q) (p : Reflect (H*P)) (q : Reflect (H*Q)) :
    mate H ∣ H := by
  have a : mate H ∣ H*P := by
    rw [←fixed p,mate,mate,Polynomial.map_mul]
    exact dvd_mul_right _ _
  have b : mate H ∣ H*Q := by
    rw [←fixed q,mate,mate,Polynomial.map_mul]
    exact dvd_mul_right _ _
  obtain ⟨U,V,t⟩ := c
  have e : U*(H*P) + V*(H*Q) = H := by
    rw [mul_left_comm,mul_left_comm V,←mul_add,t,mul_one]
  have d := dvd_add (dvd_mul_of_dvd_right a U) (dvd_mul_of_dvd_right b V)
  rwa [e] at d

theorem even_scale (u : Frame.turn P = P) (a : ℂ) : Frame.turn (C a * P) = C a * P := by
  rw [turn_mul,u,Frame.turn,C_comp]

theorem real_even (f : Free P Q) (r : Resonant P Q) (t : Reflect P) (s : Reflect Q) :
    ∃ H V W, P = H*V ∧ Q = H*W ∧ Reflect H ∧ Frame.turn V = V ∧ Frame.turn W = W := by
  obtain ⟨H,V,W,rfl,rfl,c,_⟩ := f.factor
  have h := left_ne_zero_of_mul f.nonzero.1
  obtain ⟨a,v,u⟩ := real_multiple h (factor_self c t s)
  obtain ⟨b,d⟩ := (r.cancel h).reduce c
  refine ⟨C a * H,C a⁻¹ * V,C a⁻¹ * W,?_,?_,u,even_scale b _,even_scale d _⟩
  all_goals rw [mul_mul_mul_comm (C a),←map_mul,mul_inv_cancel₀ v,map_one,one_mul]

theorem real_descent (f : Free P Q) (r : Resonant P Q)
    (t : Reflect P) (u : Reflect Q) (p : P.natDegree ≤ m) (q : Q.natDegree ≤ m) :
    ∃ H A B, Descent m P Q H A B ∧ Reflect A ∧ Reflect B := by
  obtain ⟨H,V,W,rfl,rfl,l,e,d⟩ := real_even f r t u
  have h := left_ne_zero_of_mul f.nonzero.1
  let A := Polynomial.contract 2 V
  let B := Polynomial.contract 2 W
  have a : Polynomial.expand ℂ 2 A = V := compressed e
  have b : Polynomial.expand ℂ 2 B = W := compressed d
  have y : Reflect A ∧ Reflect B := ⟨real_contract (real_cancel h l t),
    real_contract (real_cancel h l u)⟩
  refine ⟨H,A,B,⟨h,?_,Free.contract ?_,?_,?_,fun _ => y,by rw [a],by rw [b]⟩,y⟩
  · intro z g
    rw [←l,g,map_zero]
  · rw [a,b]
    exact f.cancel
  · rw [natDegree_mul h (right_ne_zero_of_mul f.nonzero.1),←a,natDegree_expand] at p
    omega
  rw [natDegree_mul h (right_ne_zero_of_mul f.nonzero.2),←b,natDegree_expand] at q
  omega

assert_kernel_only real_descent
end
end TetraStereo.Clar.Six.Eight

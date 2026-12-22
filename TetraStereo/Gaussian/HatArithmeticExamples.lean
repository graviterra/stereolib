import TetraStereo.Gaussian.HatArithmeticBits
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.End
import Mathlib.Tactic.Abel

/-!
# Graviterra — two sharpness examples on doubled dyadic alphabets

A square-zero block has an involutory commutator. A different block
squares to minus twice the identity. The latter has no close scalar
substitute because an odd exponent cannot be the valuation of a square.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

theorem quadratic (m j : ℕ) (a : ℤ) :
    bits m (a*a + 2*(2^j*2^j)) ≤ 2*j + 1 := by
  by_contra! h
  have hp : (2:ℤ)^(2*j+2) ∣ a*a + 2^(2*j+1) := by
    rw [show (2:ℤ)^(2*j+1) = 2*(2^j*2^j) by rw [pow_succ,two_mul,pow_add,mul_comm]]
    exact (pow_dvd_pow _ h).trans (bits_dvd _ _)
  have hq : (2:ℤ)^(2*j+1) ∣ a*a := by
    have h' := (pow_dvd_pow (2:ℤ) (Nat.le_succ (2*j+1))).trans hp
    exact (dvd_add_left (dvd_refl ((2:ℤ)^(2*j+1)))).mp h'
  have hr := (le_bits (N := 2*j+1) le_rfl).mpr hq
  rw [bits_mul] at hr
  have hs : (2:ℤ)^(j+1) ∣ a :=
    (pow_dvd_pow _ (show j+1 ≤ bits (2*j+1) a by omega)).trans (bits_dvd _ _)
  have ht : (2:ℤ)^(2*j+2) ∣ a*a := by
    rw [show 2*j+2 = j+1+(j+1) by omega,pow_add]
    exact mul_dvd_mul hs hs
  have hle := le_exponent ((dvd_add_right ht).mp hp)
  omega

def Doubled (A : Type) [AddCommGroup A] :=
  ∃ X Y T : AddMonoid.End A, X*X = 0 ∧
    (X*Y-Y*X)*(X*Y-Y*X) = 1 ∧ T*T = -(1+1)

theorem blocks (I A : Type) [AddCommGroup A] : Doubled (I → A × A) := by
  let X : AddMonoid.End (I → A × A) :=
    { toFun := fun x i => ((x i).2,0)
      map_zero' := rfl
      map_add' := fun _ _ => funext fun _ => Prod.ext rfl (zero_add 0).symm }
  let Y : AddMonoid.End (I → A × A) :=
    { toFun := fun x i => (0,(x i).1)
      map_zero' := rfl
      map_add' := fun _ _ => funext fun _ => Prod.ext (zero_add 0).symm rfl }
  let T : AddMonoid.End (I → A × A) :=
    { toFun := fun x i => (-((x i).2+(x i).2),(x i).1)
      map_zero' := by
        funext i
        exact Prod.ext (by change -(0+0:A) = 0; rw [zero_add,neg_zero]) rfl
      map_add' := by
        intro x y
        funext i
        refine Prod.ext ?_ rfl
        change -((x i).2+(y i).2+((x i).2+(y i).2)) =
          -((x i).2+(x i).2) + -((y i).2+(y i).2)
        abel }
  refine ⟨X,Y,T,rfl,?_,?_⟩
  · apply AddMonoidHom.ext
    intro x
    funext i
    change ((x i).1 - 0 - 0,0 - (0-(x i).2)) = x i
    rw [sub_zero,sub_zero,zero_sub,zero_sub,neg_neg]
  apply AddMonoidHom.ext
  intro x
  funext i
  rfl

#print axioms quadratic
#print axioms blocks

end Graviterra.Hat.Arithmetic

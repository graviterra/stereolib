import TetraStereo.Combinatorics.UniversalMolClarSixForest

/-! # A signed sum of joint probabilities

The two right outcomes are set to stored X+. The sum runs over
all bit strings, including the four choices of the omitted labels.
The additional factor four converts this duplicated sum into the
unnormalized operator (1+X)(1+X) times a spectator character.
-/
namespace TetraStereo.Clar.Six
open Finset Packed Columns Matching MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def setting (H : I → Bool) (z : Bits I) : Sites I → ℂ
  | .inl i => pt z (.inl i)
  | .inr j => if H j then 0 else pt z (.inr j)

def testRow (H : I → Bool) (T : List (Sites I)) (u : Poly (Sites I)) :=
  4 * ∑ z : Bits I, character T z * eval (setting H z) u

omit [Fintype I] [DecidableEq I] in
theorem setting_grid (H : I → Bool) (z : Bits I) (i) : setting H z i ∈ grid := by
  cases i <;> simp only [setting,pt] <;> split_ifs <;> simp [grid]

theorem row_sub (H : I → Bool) (T : List (Sites I)) (u v : Poly (Sites I)) :
    testRow H T (u-v) = testRow H T u - testRow H T v := by
  simp only [testRow,map_sub,mul_sub,sum_sub_distrib]

theorem row_mul (H : I → Bool) (T : List (Sites I)) (a : ℂ) (u : Poly (Sites I)) :
    testRow H T (C a * u) = a * testRow H T u := by
  simp only [testRow,map_mul,eval_C,mul_left_comm _ a,←mul_sum]

theorem row_expansion {V : Type*} [Fintype V] (H : I → Bool) (T : List (Sites I))
    (a : V → ℂ) (G : V → Poly (Sites I)) :
    testRow H T (∑ i, C (a i) * G i) = ∑ i, a i * testRow H T (G i) := by
  simp only [←row_mul]
  simp only [testRow,map_sum,mul_sum]
  rw [sum_comm]

variable {n : ℕ} {E : Slots n → Slots n → Prop} {H : Holes (n+1)}

theorem at_cut (p : Equiv.Perm (Slots n)) (H : Holes (n+1)) (z : Bits (Slots n)) :
    eval (setting H z) (dimer p) = if cut H p z then (2⁻¹:ℂ)^zeros H else 0 := by
  let t : Tests (n+1) := ⟨1,fun i => (z (.inl i)).toNat,fun i => (z (.inr i)).toNat⟩
  have b (v : Bool) : v.toNat.testBit 0 = v := by cases v <;> rfl
  have y : setting H z = mixed t H 0 := by
    funext i
    cases i <;> simp [setting,mixed,t,Stripe.spin,pt,b]
  have u : holds t H p 0 ↔ cut H p z := by simp only [holds,cut,t,b]
  rw [y,at_right,if_congr u rfl rfl]

def indicator {J : Type*} [DecidableEq J] (R : J → J) (T : List J) :=
  (oddLabels (T.map R)).isEmpty

theorem column_read {f : Forest} (P Q : Drawing E) (two : zeros H = 2)
    (h : Groups H P.val Q.val f) (T : List (Sites (Slots n))) :
    testRow H T (column (duo P Q)) = (2:ℂ)^blocks (leader (n := n) f) *
      (if indicator (part H P.val f) T then 1 else 0) := by
  have point (z : Bits (Slots n)) :
      character T z * eval (setting H z) (column (duo P Q)) =
        (1/16:ℂ) * (if Along (part H P.val f) z then character T z else 0) := by
    rw [←factor _ _ _ (show code P.val Q.val = (duo P Q).val from rfl),
      map_mul,at_cut,at_cut,two,←h.cut_iff]
    by_cases p : cut H P.val z <;> by_cases q : cut H Q.val z <;> simp [p,q]; ring
  unfold testRow
  simp_rw [point]
  rw [←mul_sum,partition_sum h.idem T,part_blocks,two,pow_add]
  unfold indicator
  split <;> ring

assert_kernel_only column_read
end
end TetraStereo.Clar.Six

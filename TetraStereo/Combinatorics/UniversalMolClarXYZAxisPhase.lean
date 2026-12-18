import TetraStereo.Combinatorics.UniversalMolClarXYZHamming

/-! # The square of every ordered column is real

The sign of the conjugated square of one local determinant factors
into two vertex signs. Multiplication along a matching then removes
all dependence on the matching from this sign.
-/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}

def tint (p : Axis) : G := if p = 0 then (-1,0) else (1,0)
def polar (p q : Axis) : G := if p = q then (1,0) else -gm (tint p) (tint q)

theorem roots : ∀ p q x y, gm (gs (bond p q x y)) (gs (bond p q x y)) =
    gm (polar p q) (gm (bond p q x y) (bond p q x y)) := by decide +kernel

def parity (x : ℤ) : ℂ := if x % 2 = 0 then 1 else -1
def signR (c : Chart E) (i : I) := parity (c.R i).2 * embed (tint (right c i))
def signL (c : Chart E) (j : I) := -parity (c.L j).2 * embed (tint (left c j))

theorem parity_n (x : ℤ) : parity (x+1) = -parity x := by
  unfold parity
  split_ifs <;> first | omega | simp

theorem parity_sq (x : ℤ) : parity x * parity x = 1 := by
  unfold parity; split <;> simp

theorem tint_sq (p : Axis) : embed (tint p) * embed (tint p) = 1 := by
  have m : ∀ q, gm (tint q) (tint q) = (1,0) := by decide +kernel
  rw [←mul,m,one]

omit [Fintype I] in
theorem signs (c : Chart E) (e : E i j) :
    embed (polar (right c i) (left c j)) = signR c i * signL c j := by
  rw [signR,signL,mul_mul_mul_comm,polar]
  split
  next k =>
    have r := (colors e).mp k
    rw [k,tint_sq,r,north];simp [parity_n,parity_sq,one]
  next k =>
    have n : c.L j ≠ north (c.R i) := mt (colors e).mpr k
    have h : (c.L j).2 = (c.R i).2 := by
      rcases around (c.near _ _ e) with h|h|h
      · rw [h]
      · rw [h];rfl
      exact (n h).elim
    rw [neg,mul,h,mul_neg,parity_sq,neg_one_mul]

omit [Fintype I] in
theorem edge_sq (c : Chart E) (e : E i j) (z : Bits I) :
    (conj (edge c z i j))^2 = (signR c i * signL c j) * (edge c z i j)^2 := by
  rw [←signs _ e,edge,sq,sq,←adj,←mul,roots,mul,mul]

assert_kernel_only edge_sq
end
end TetraStereo.Clar.XYZ

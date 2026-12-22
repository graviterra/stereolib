import TetraStereo.Combinatorics.FourLawSeriesShift

namespace TetraStereo.Four.Series
noncomputable section
open Finset PowerSeries
open scoped Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {K : Type} [Field K]

variable {p : ℕ} {f : PowerSeries K}

def delta (f : PowerSeries K) (n : ℕ) :=
  coeff n f - coeff 1 f * coeff (n-1) f

def lower (f : PowerSeries K) (n : ℕ) :=
  coeff 1 f ^ 2 * coeff (n-2) f

structure Rows (n j : ℕ) (x y z : K) : Prop where
  one : n*x + 2*y = z
  three : (n.choose 3 : K)*x + ((n-2).choose 2 : K)*y = (j.choose 2 : K)*z
  five : (n.choose 5 : K)*x + ((n-2).choose 4 : K)*y = (j.choose 4 : K)*z

private theorem coeff_five (h : Shape p f) {n : ℕ} (lo : 5 ≤ n) (lt : n < p)
    (ban : OddBan n) : core f n 5 + coeff 1 f * core f (n-1) 4 = 0 := by
  have t := triple_coeff f lo
  rw [h.full n lt ban,Polynomial.coeff_zero] at t
  simpa [sum_range_succ,h.unit,h.flat 2 (by decide) (by decide),h.flat 3 (by decide) (by decide),
    h.flat 4 (by decide) (by decide),h.flat 5 (by decide) (by decide)] using t.symm

theorem Shape.rows (h : Shape p f) {n j : ℕ} {v : K} (lo : 5 ≤ n) (lt : n < p)
    (ban : OddBan n) (top : ∀ q, middle f n q 2 = 0)
    (prev : ∀ q, middle f (n-1) q 2 = v * j.choose q) :
    Rows n j (delta f n) (lower f n) (coeff 1 f*v) := by
  have e1 := h.one lt ban
  have e3 := h.three lt ban (by omega)
  rw [h.flat 2 (by decide) (by decide), h.flat 3 (by decide) (by decide),
    zero_mul,zero_mul,add_zero,add_zero] at e3
  have e5 := coeff_five h lo lt ban
  have s1 : (n-1)%2=0 := by have := ban.1; omega
  have s2 : (n-1-1)%2=1 := by have := ban.1; omega
  have g (q : ℕ) :
      core f n q = coeff n f * ((0:ℕ).choose q + (-1:K) * n.choose q) +
        (coeff 1 f * coeff (n-1) f * ((-1:K) * (1:ℕ).choose q + (1:K)*(n-1).choose q) + 0) := by
    rw [edge h.unit (by omega),middle_eq _ _ _ 1 (by omega),top,odd_sign ban.1,even_sign s1,pow_one]
  have a (q : ℕ) :
      core f (n-1) q = coeff (n-1) f * ((0:ℕ).choose q + (1:K)*(n-1).choose q) +
        (coeff 1 f * coeff (n-2) f * ((-1:K)*(1:ℕ).choose q + (-1:K)*(n-2).choose q) +
          v*j.choose q) := by
    rw [edge h.unit (by omega),middle_eq _ _ _ 1 (by omega),prev,even_sign s1,
      odd_sign s2,pow_one,show n-1-1=n-2 by omega]
  have ps (q : ℕ) : (n.choose (q+1) : K) = (n-1).choose q + ((n-1).choose (q+1) : K) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.choose_succ_succ']
    rw [Nat.cast_add]
  rw [g,a] at e1 e3 e5
  norm_num [Nat.cast_sub (by omega : 1 ≤ n),Nat.choose_eq_zero_of_lt (by decide : 1 < 3),
    Nat.choose_eq_zero_of_lt (by decide : 1 < 5),Nat.choose_eq_zero_of_lt (by decide : 1 < 2),
    Nat.choose_eq_zero_of_lt (by decide : 1 < 4)] at e1 e3 e5
  constructor
  · unfold delta lower
    linear_combination -e1
  · unfold delta lower
    linear_combination -e3 - coeff 1 f * coeff (n-1) f * ps 2
  · unfold delta lower
    linear_combination -e5 - coeff 1 f * coeff (n-1) f * ps 4

variable {n j : ℕ} {x y z : K}

theorem Rows.low (h : Rows n j x y z) (lo : 5 ≤ n) (lj : 1 ≤ j) :
    ((n:K)-2)*(n-7:K)*y = (3*(j:K)*(j-1:K)-(n-1:K)*(n-2:K))*z := by
  have c := bin2 (K:=K) (n:=n-2) (by omega)
  rw [Nat.cast_sub (by omega : 2 ≤ n)] at c
  push_cast at c
  linear_combination 6*h.three - ((n:K)-1)*((n:K)-2)*h.one -
    x * bin3 (K:=K) (n:=n) (by omega) - 3*y*c + 3*z*bin2 (K:=K) lj

theorem Rows.high (h : Rows n j x y z) (lo : 5 ≤ n) (lj : 3 ≤ j) :
    (3*(n:K)-23)*(n-2:K)*(n-3:K)*(n-4:K)*y =
      (5*(j:K)*(j-1:K)*(j-2:K)*(j-3:K)-(n-1:K)*(n-2:K)*(n-3:K)*(n-4:K))*z := by
  have c := bin4 (K:=K) (n:=n-2) (by omega)
  rw [Nat.cast_sub (by omega : 2 ≤ n)] at c
  push_cast at c
  linear_combination 120*h.five - ((n:K)-1)*((n:K)-2)*((n:K)-3)*((n:K)-4)*h.one -
    x * bin5 (K:=K) (n:=n) (by omega) - 5*y*c + 5*z*bin4 (K:=K) lj

theorem Rows.det (h : Rows (2*j+1) j x y z) (lo : 14 ≤ j) :
    2*(j:K)*(j-6:K)*(j-1:K)^2*(j+1:K)*(2*(j:K)-1)*z = 0 := by
  have a := h.low (by omega) (by omega)
  have b := h.high (by omega) (by omega)
  push_cast at a b
  linear_combination
    (3*(2*(j:K)+1)-23)*(2*(j:K)-1)*(2*(j:K)-2)*(2*(j:K)-3)*a -
    (2*(j:K)-1)*(2*(j:K)-6)*b

variable [Fact p.Prime]

theorem Rows.quadratic {u v w : ZMod p} (h : Rows (2*j+1) j u v w)
    (lo : 14 ≤ j) (lt : 2*j+1 < p) : w = 0 := by
  have a : (2:ZMod p) ≠ 0 := by simpa using nz 2 (by omega) (by omega : 2<p)
  have b := nz j (by omega) (by omega : j<p)
  have c : (j:ZMod p)-6 ≠ 0 := by
    simpa using nz_sub (show j<p by omega) (show 6<p by omega) (by omega)
  have d : (j:ZMod p)-1 ≠ 0 := by
    simpa using nz_sub (show j<p by omega) (show 1<p by omega) (by omega)
  have e : (j:ZMod p)+1 ≠ 0 := by
    simpa using nz (j+1) (by omega) (by omega : j+1<p)
  have k : 2*(j:ZMod p)-1 ≠ 0 := by
    simpa using nz_sub (show 2*j<p by omega) (show 1<p by omega) (by omega)
  exact (mul_eq_zero.mp (h.det lo)).resolve_left (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero a b) c) (pow_ne_zero _ d)) e) k)

theorem Rows.linear {u v : ZMod p} (h : Rows n 3 u v 0)
    (lo : 9 ≤ n) (lt : n < p) : u = 0 ∧ v = 0 := by
  have a : (n:ZMod p)-2 ≠ 0 := by
    simpa using nz_sub lt (show 2<p by omega) (by omega)
  have b : (n:ZMod p)-7 ≠ 0 := by
    simpa using nz_sub lt (show 7<p by omega) (by omega)
  have e := h.low (by omega) (by decide)
  rw [mul_zero] at e
  have v0 := (mul_eq_zero.mp e).resolve_left (mul_ne_zero a b)
  have e' := h.one
  rw [v0,mul_zero,add_zero] at e'
  exact ⟨(mul_eq_zero.mp e').resolve_left (nz _ (by omega) lt),v0⟩

end
end TetraStereo.Four.Series

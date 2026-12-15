import TetraStereo.Combinatorics.UniversalGaugeRing

/-! # Exact two-valued optimum for the same pair of ring frames

There are two possible costs on each of the two copy edges that join
different phases. Every other measured edge is either perfect or worse
than both costs. The latter assertion needs uniform bounds when ordinary
lengths are used.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {n i j : ℕ} {ρ a b : ℝ} {x y : Site n}

def residual (sq : Bool) (ρ : ℝ) (i j : ℕ) (a b : ℝ) :=
  if sq then |a-b| * ρ^2
  else |Real.sqrt (base 2 i j + a*ρ^2) - Real.sqrt (base 2 i j + b*ρ^2)|

def copyCost (sq : Bool) (n : ℕ) (ρ b : ℝ) := residual sq ρ 0 (20*n) (8/3) b

theorem nonneg_cost (sq : Bool) (n : ℕ) (ρ b : ℝ) : 0 ≤ copyCost sq n ρ b := by
  unfold copyCost residual
  split <;> positivity

theorem gap_eq (sq : Bool) (ρ : ℝ) (link : Allowed x.2 y.2) (c d : Color) :
    gap sq ρ x y c d = residual sq ρ (place x) (place y) (weight x.2 y.2) (delta c d) := by
  cases sq
  · simp only [residual,Bool.false_eq_true,if_false]
    rw [← start_sq ρ (place x) (place y) link,← tip_sq,Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
    rfl
  simp only [gap,if_true,refAtom,movAtom,start_sq ρ _ _ link,tip_sq,
    add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ρ),residual]

theorem zero_residual (sq : Bool) (ρ a : ℝ) (i j : ℕ) :
    residual sq ρ i j a a = 0 := by simp [residual]

theorem aligned {L : ℕ} : (9/10:ℝ)*L ≤ |(↑(0:ℕ):ℝ)-L| ∧
    |(↑(0:ℕ):ℝ)-L| ≤ (11/10:ℝ)*L := by
  simp only [Nat.cast_zero,zero_sub,abs_neg,Nat.abs_cast]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) L]

theorem cost_order (sq : Bool) (hn : 0 < n) (h : ρ ∈ Set.Ioc (0:ℝ) 1) :
    copyCost sq n ρ 0 < copyCost sq n ρ 8 := by
  cases sq
  · have size : 1 ≤ 20*n := by omega
    exact (ordinary_close size h aligned.1 aligned.2 (a:=8/3) (b:=0) (by norm_num)
      (by norm_num) (by norm_num)).trans_lt
      (ordinary_far size h aligned.1 aligned.2 (a:=8/3) (b:=8) (by norm_num) (by norm_num) (by norm_num))
  change |8/3-0| * ρ^2 < |8/3-8| * ρ^2
  exact mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos h.1)

theorem expensive (sq : Bool) (h : ρ ∈ Set.Ioc (0:ℝ) 1) (link : Allowed x.2 y.2)
    (ha : a ∈ Set.Icc (0:ℝ) 8) (hb : b ∈ Set.Icc (0:ℝ) 8) (e : |a-b| = 8) :
    copyCost sq n ρ 8 < residual sq ρ (place x) (place y) a b := by
  cases sq
  · let L := 20*n
    have size : 1 ≤ L := by have := x.1.isLt; unfold L; omega
    have space := place_spacing (x:=x) (y:=y) link
    have hi := (ordinary_bounds size h aligned.1 aligned.2
      (a:=8/3) (b:=8) (by norm_num) (by norm_num)).1
    have lo := (ordinary_bounds size h space.1 space.2 ha hb).2
    rw [e] at lo
    rw [show |(8:ℝ)/3-8| = 16/3 by norm_num] at hi
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) L)
    change |Real.sqrt (base 2 0 L + 8/3*ρ^2) - Real.sqrt (base 2 0 L + 8*ρ^2)| * L <
      |Real.sqrt (base 2 (place x) (place y) + a*ρ^2) -
        Real.sqrt (base 2 (place x) (place y) + b*ρ^2)| * L
    linarith only [hi,lo,sq_pos_of_pos h.1]
  change |8/3-8| * ρ^2 < |a-b| * ρ^2
  rw [e]
  exact mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos h.1)

def Soft (x y : Site n) := x.1 = y.1 ∧ ((x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 2 ∧ y.2 = 3))

theorem copy_value (sq : Bool) (ρ : ℝ) (edge : Soft x y) (c d : Color) :
    gap sq ρ x y c d = copyCost sq n ρ (delta c d) := by
  have link : Allowed x.2 y.2 := edge.2.imp_right fun e => .inr (.inl e)
  have eq : place y = place x + 20*n ∧ weight x.2 y.2 = 8/3 := by
    unfold place
    rcases edge with ⟨r,⟨p,q⟩|⟨p,q⟩⟩ <;> rw [p,q,r] <;> norm_num [layer,weight]; omega
  have e : base 2 (place x) (place y) = base 2 0 (20*n) := by
    rw [eq.1]
    simp [base]
  rw [gap_eq _ _ link,eq.2]
  simp only [copyCost,residual,e]

assert_kernel_only gap_eq
assert_kernel_only cost_order
assert_kernel_only expensive
assert_kernel_only copy_value
end
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod

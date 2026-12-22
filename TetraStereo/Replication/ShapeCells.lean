import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjacent rays at a finite budget

By adding the endpoint vectors we obtain a new affordable ray or a
certificate that every interior word is too expensive.
-/

noncomputable section

namespace Replication.Shape

/-- Prices are positive and both singleton probes are available. -/
structure Budget where
  u : ℕ
  v : ℕ
  n : ℕ
  hu : 0 < u
  hv : 0 < v
  fu : u ≤ n
  fv : v ≤ n

/-- Adjacent rays at the given budget. -/
structure Cell (t : Budget) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ha : 0 < a
  hd : 0 < d
  det : a * d = b * c + 1
  left : t.u * a + t.v * b ≤ t.n
  right : t.u * c + t.v * d ≤ t.n
  outside : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d)

variable {t : Budget}

def Cell.Contains (s : Cell t) (x y : ℝ) : Prop :=
  s.b * x ≤ s.a * y ∧ s.c * y ≤ s.d * x

private theorem refine_cell {x y : ℝ} (k a b c d : ℕ)
    (ha : 0 < a) (hd : 0 < d) (det : a * d = b * c + 1)
    (left : t.u * a + t.v * b ≤ t.n) (right : t.u * c + t.v * d ≤ t.n)
    (lo : b * x ≤ a * y) (hi : c * y ≤ d * x)
    (hk : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d) + k) :
    ∃ s : Cell t, s.Contains x y := by
  induction k generalizing a b c d with
  | zero => exact ⟨⟨a,b,c,d,ha,hd,det,left,right,by omega⟩, lo, hi⟩
  | succ k ih =>
    by_cases done : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d)
    · exact ⟨⟨a,b,c,d,ha,hd,det,left,right,done⟩, lo, hi⟩
    have mid : t.u * (a+c) + t.v * (b+d) ≤ t.n := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rcases le_total (((b+d : ℕ) : ℝ) * x) (((a+c : ℕ) : ℝ) * y) with h|h
    · refine ih (a+c) (b+d) c d (by omega) hd ?_ mid right h hi ?_
      · rw [Nat.add_mul, Nat.add_mul, det, Nat.mul_comm d]
        omega
      · have hpos := Nat.mul_pos t.hv hd
        rw [Nat.mul_add, Nat.mul_add]
        omega
    · refine ih a b (a+c) (b+d) ha (by omega) ?_ left mid lo h ?_
      · rw [Nat.mul_add, Nat.mul_add, det, Nat.mul_comm a b]
        omega
      · have hpos := Nat.mul_pos t.hu ha
        rw [Nat.mul_add, Nat.mul_add]
        omega

/-- The cells cover every nonnegative real direction, including their boundaries. -/
theorem cover (t : Budget) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ s : Cell t, s.Contains x y := by
  apply refine_cell (x := x) (y := y) (t.n+1) 1 0 0 1 (by decide) (by decide)
    (by decide) (by simpa using t.fu) (by simpa using t.fv)
  · simpa using hy
  · simpa using hx
  · omega

/-- Every strict interior word costs at least the sum of the two endpoint costs. -/
theorem Cell.excludes (s : Cell t) (m n : ℕ) (hm : t.u * m + t.v * n ≤ t.n) :
    s.a * n ≤ s.b * m ∨ s.d * m ≤ s.c * n := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  have mx : s.a + s.c ≤ m := by
    have h₃ := Nat.mul_le_mul_left s.a (Nat.succ_le_of_lt h₂)
    have h₄ := Nat.mul_le_mul_left s.c (Nat.succ_le_of_lt h₁)
    have h₅ := congrArg (fun u => u * m) s.det
    dsimp only at h₅
    nlinarith only [h₃, h₄, h₅]
  have ny : s.b + s.d ≤ n := by
    have h₃ := Nat.mul_le_mul_left s.b (Nat.succ_le_of_lt h₂)
    have h₄ := Nat.mul_le_mul_left s.d (Nat.succ_le_of_lt h₁)
    have h₅ := congrArg (fun u => u * n) s.det
    dsimp only at h₅
    nlinarith only [h₃, h₄, h₅]
  have h₆ := Nat.mul_le_mul_left t.u mx
  have h₇ := Nat.mul_le_mul_left t.v ny
  rw [Nat.mul_add] at h₆ h₇
  have := s.outside
  omega

#print axioms cover
#print axioms Cell.excludes
end Replication.Shape

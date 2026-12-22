import TetraStereo.Replication.ShapeCells
import Mathlib.Tactic.FieldSimp

/-!
# The exact loss on two priced probes

A row is a pair of gains (target minus rival). Neither gain may exceed one.
This includes every row with sum of positive gains at most one.
The two attaining rows satisfy the stronger, summed bound.
-/

noncomputable section
namespace Replication.Shape

variable {t : Budget} {I : Type*}

/-- Gains are at most one, and each affordable word is blocked by some rival. -/
def Blocked (t : Budget) (f g : I → ℝ) : Prop :=
  (∀ i, f i ≤ 1 ∧ g i ≤ 1) ∧
  ∀ m n : ℕ, t.u * m + t.v * n ≤ t.n → ∃ i, m * f i + n * g i ≤ 0

namespace Cell
variable (s : Cell t)

def rising (x y : ℝ) := y - s.b / (s.a : ℝ) * x

def falling (x y : ℝ) := x - s.c / (s.d : ℝ) * y

def tent (x y : ℝ) := min (s.rising x y) (s.falling x y)

private theorem one_side {a b x y p q : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (h : b * x ≤ a * y) (hq : q ≤ 1) (hw : a * p + b * q ≤ 0) :
    x * p + y * q ≤ y - b / a * x := by
  have r : 0 ≤ y - b / a * x := by
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ ha, mul_comm y]
    exact h
  have l : p + b / a * q ≤ 0 := by
    rw [div_mul_eq_mul_div, ← le_neg_iff_add_nonpos_right, ← neg_div, le_div_iff₀ ha]
    linarith
  linarith [mul_nonpos_of_nonneg_of_nonpos hx l, mul_le_mul_of_nonneg_left hq r]

/-- No hidden gain above the tent is possible, even with separate entry caps. -/
theorem upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : s.Contains x y)
    {f g : I → ℝ} (hf : Blocked t f g) :
    ∃ i, x * f i + y * g i ≤ s.tent x y := by
  rcases le_total (s.rising x y) (s.falling x y) with h|h
  · obtain ⟨i, hi⟩ := hf.2 _ _ s.left
    rw [tent, min_eq_left h]
    exact ⟨i, one_side (Nat.cast_pos.mpr s.ha) hx hxy.1 (hf.1 i).2 hi⟩
  · obtain ⟨i, hi⟩ := hf.2 _ _ s.right
    rw [tent, min_eq_right h]
    rw [add_comm] at hi
    exact ⟨i, by rw [add_comm]; exact one_side (Nat.cast_pos.mpr s.hd) hy hxy.2 (hf.1 i).1 hi⟩

def first (i : Bool) : ℝ := if i then 1 else -(s.b / (s.a : ℝ))
def second (i : Bool) : ℝ := if i then -(s.c / (s.d : ℝ)) else 1

theorem summed (i : Bool) : max (s.first i) 0 + max (s.second i) 0 = 1 := by
  cases i
  · simp [first, second, max_eq_right (neg_nonpos.mpr (div_nonneg
      (Nat.cast_nonneg (α := ℝ) s.b) (Nat.cast_nonneg s.a)))]
  · simp [first, second, max_eq_right (neg_nonpos.mpr (div_nonneg
      (Nat.cast_nonneg (α := ℝ) s.c) (Nat.cast_nonneg s.d)))]

theorem realizes : Blocked t s.first s.second := by
  constructor
  · intro i
    have h := s.summed i
    constructor <;> linarith [le_max_left (s.first i) 0, le_max_left (s.second i) 0,
      le_max_right (s.first i) 0, le_max_right (s.second i) 0]
  intro m n hm
  rcases s.excludes m n hm with h|h
  · refine ⟨false, ?_⟩
    simp only [first, second, Bool.false_eq_true, if_false, mul_one, mul_neg]
    have e : (n : ℝ) ≤ m * ((s.b : ℝ) / s.a) := by
      rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr s.ha), mul_comm, mul_comm (m : ℝ)]
      exact_mod_cast h
    linarith
  · refine ⟨true, ?_⟩
    simp only [first, second, if_true, mul_one, mul_neg]
    have e : (m : ℝ) ≤ n * ((s.c : ℝ) / s.d) := by
      rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr s.hd), mul_comm, mul_comm (n : ℝ)]
      exact_mod_cast h
    linarith

/-- A single pair of rivals attains the optimum simultaneously on the entire cell. -/
theorem exact_tent (x y : ℝ) :
    min (x * s.first false + y * s.second false)
        (x * s.first true + y * s.second true) = s.tent x y := by
  simp only [first, second, Bool.false_eq_true, if_false, if_true, tent, rising, falling]
  congr 1 <;> ring

def P := t.u * s.a + t.v * s.b
def Q := t.u * s.c + t.v * s.d
def D := s.d * s.P + s.a * s.Q

theorem Ppos : 0 < s.P := Nat.add_pos_left (Nat.mul_pos t.hu s.ha) _
theorem Qpos : 0 < s.Q := Nat.add_pos_right _ (Nat.mul_pos t.hv s.hd)
theorem Dpos : 0 < s.D := Nat.add_pos_left (Nat.mul_pos s.hd s.Ppos) _

theorem cost_identity (x y : ℝ) :
    (s.d * s.P : ℕ) * s.falling x y + (s.a * s.Q : ℕ) * s.rising x y = t.u * x + t.v * y := by
  have ha : (s.a : ℝ) ≠ 0 := (Nat.cast_pos.mpr s.ha).ne'
  have hd : (s.d : ℝ) ≠ 0 := (Nat.cast_pos.mpr s.hd).ne'
  have det : (s.a : ℝ) * s.d = s.b * s.c + 1 := by exact_mod_cast s.det
  simp only [P, Q, falling, rising, Nat.cast_mul, Nat.cast_add]
  field_simp
  linarith only [congrArg (fun z : ℝ => z * (t.u * x + t.v * y)) det]

theorem peak (x y : ℝ) :
    s.D * s.tent x y ≤ t.u * x + t.v * y := by
  rw [← s.cost_identity, D, Nat.cast_add, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))

def X := s.a * (s.c + s.d)
def Y := s.d * (s.a + s.b)

theorem apex : s.rising s.X s.Y = 1 ∧ s.falling s.X s.Y = 1 := by
  have ha : (s.a : ℝ) ≠ 0 := (Nat.cast_pos.mpr s.ha).ne'
  have hd : (s.d : ℝ) ≠ 0 := (Nat.cast_pos.mpr s.hd).ne'
  have det : (s.a : ℝ) * s.d = s.b * s.c + 1 := by exact_mod_cast s.det
  simp only [rising, falling, X, Y, Nat.cast_mul, Nat.cast_add]
  constructor <;> field_simp <;> linarith only [det]

theorem apex_cost : t.u * s.X + t.v * s.Y = s.D := by
  unfold D P Q X Y
  ring

theorem unit_costs (hu : t.u = 1) (hv : t.v = 1) :
    s.D = s.P * s.Q + 1 := by
  unfold D P Q
  rw [hu, hv]
  linarith only [s.det]

theorem decompose (x y : ℝ) :
    x = (s.a * s.d : ℕ) * s.falling x y + (s.a * s.c : ℕ) * s.rising x y ∧
    y = (s.b * s.d : ℕ) * s.falling x y + (s.d * s.a : ℕ) * s.rising x y := by
  have ha : (s.a : ℝ) ≠ 0 := (Nat.cast_pos.mpr s.ha).ne'
  have hd : (s.d : ℝ) ≠ 0 := (Nat.cast_pos.mpr s.hd).ne'
  have det : (s.a : ℝ) * s.d = s.b * s.c + 1 := by exact_mod_cast s.det
  simp only [rising, falling, Nat.cast_mul]
  constructor
  · field_simp
    linarith only [congrArg (fun z : ℝ => z * x) det]
  · field_simp
    linarith only [congrArg (fun z : ℝ => z * y) det]

/-- Exact excess cost over a proposed positive gain. -/
theorem excess (x y z : ℝ) :
    t.u * x + t.v * y - s.D * z =
    (s.d * s.P : ℕ) * (s.falling x y - z) + (s.a * s.Q : ℕ) * (s.rising x y - z) := by
  rw [← s.cost_identity, D, Nat.cast_add]
  ring

/-- Equality forces the apex direction. -/
theorem rigidity {x y z : ℝ} (h : z ≤ s.tent x y) (he : t.u * x + t.v * y ≤ s.D * z) :
    x = s.X * z ∧ y = s.Y * z := by
  have h₁ := sub_nonneg.mpr ((le_min_iff.mp h).1)
  have h₂ := sub_nonneg.mpr ((le_min_iff.mp h).2)
  have p : 0 < ((s.d * s.P : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos s.hd s.Ppos)
  have q : 0 < ((s.a * s.Q : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos s.ha s.Qpos)
  have r : s.rising x y = z := by
    by_contra hn
    have hp := mul_pos q (lt_of_le_of_ne' h₁ (sub_ne_zero.mpr hn))
    linarith only [s.excess x y z, he, hp, mul_nonneg p.le h₂]
  have f : s.falling x y = z := by
    by_contra hn
    have hp := mul_pos p (lt_of_le_of_ne' h₂ (sub_ne_zero.mpr hn))
    linarith only [s.excess x y z, he, hp, mul_nonneg q.le h₁]
  obtain ⟨a,b⟩ := s.decompose x y
  rw [r, f] at a b
  simp only [X, Y, Nat.cast_mul, Nat.cast_add] at *
  constructor <;> linarith

end Cell

#print axioms Cell.upper
#print axioms Cell.summed
#print axioms Cell.realizes
#print axioms Cell.exact_tent
#print axioms Cell.cost_identity
#print axioms Cell.peak
#print axioms Cell.apex
#print axioms Cell.apex_cost
#print axioms Cell.unit_costs
#print axioms Cell.decompose
#print axioms Cell.excess
#print axioms Cell.rigidity
end Replication.Shape

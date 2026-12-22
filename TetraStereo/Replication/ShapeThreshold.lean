import TetraStereo.Replication.ShapeTent

/-!
# The optimal denominator for arbitrary integer prices

On two probes the sharp denominator is the cheapest unaffordable
word with at least one coordinate equal to one. Every interior cell
has strictly larger denominator, even if there are cheaper unaffordable words.
-/

noncomputable section
namespace Replication.Shape

variable {t : Budget} {I : Type*}

namespace Budget
variable (t : Budget)

def fromU := t.u + t.v * ((t.n - t.u) / t.v + 1)
def fromV := t.v + t.u * ((t.n - t.v) / t.u + 1)
def threshold := min t.fromU t.fromV

theorem frontier {u v n : ℕ} (hu : u ≤ n) (hv : 0 < v) :
    u + v * ((n-u)/v) ≤ n ∧
    n < u + v * ((n-u)/v + 1) ∧
    u + v * ((n-u)/v + 1) ≤ n + v := by
  have := Nat.mod_add_div (n-u) v
  have := Nat.mod_lt (n-u) hv
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem bounds : t.n < t.threshold ∧ t.threshold ≤ t.n + min t.u t.v := by
  obtain ⟨_,a,b⟩ := frontier t.fu t.hv
  obtain ⟨_,c,d⟩ := frontier t.fv t.hu
  unfold threshold fromU fromV
  omega

theorem least {m n : ℕ} (he : t.n < t.u * m + t.v * n) (h : m = 1 ∨ n = 1) :
    t.threshold ≤ t.u * m + t.v * n := by
  rcases h with rfl|rfl
  · rw [Nat.mul_one] at *
    have lt : (t.n - t.u) / t.v < n := by
      by_contra! hn
      have := Nat.mul_le_mul_left t.v hn
      have := (frontier t.fu t.hv).1
      omega
    exact (min_le_left _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.v lt) t.u)
  · rw [Nat.mul_one, Nat.add_comm] at he ⊢
    have lt : (t.n - t.v) / t.u < m := by
      by_contra! hm
      have := Nat.mul_le_mul_left t.u hm
      have := (frontier t.fv t.hu).1
      omega
    exact (min_le_right _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.u lt) t.v)

def atU : Cell t where
  a := 1
  b := (t.n - t.u) / t.v
  c := 0
  d := 1
  ha := by decide
  hd := by decide
  det := by simp
  left := by simpa using (frontier t.fu t.hv).1
  right := by simpa using t.fv
  outside := by simpa [Nat.mul_add, Nat.add_assoc] using (frontier t.fu t.hv).2.1

def atV : Cell t where
  a := 1
  b := 0
  c := (t.n - t.v) / t.u
  d := 1
  ha := by decide
  hd := by decide
  det := by simp
  left := by simpa using t.fu
  right := by simpa [Nat.add_comm] using (frontier t.fv t.hu).1
  outside := by
    have h := (frontier t.fv t.hu).2.1
    simp [Nat.mul_add] at h ⊢
    omega

theorem endpoint : ∃ s : Cell t, s.D = t.threshold ∧ (s.X = 1 ∨ s.Y = 1) := by
  rcases le_total t.fromU t.fromV with h|h
  · refine ⟨t.atU, ?_, Or.inl rfl⟩
    rw [threshold, min_eq_left h]
    simp [fromU, Cell.D, Cell.P, Cell.Q, atU, Nat.mul_add, Nat.add_assoc]
  · refine ⟨t.atV, ?_, Or.inr rfl⟩
    rw [threshold, min_eq_right h]
    simp [fromV, Cell.D, Cell.P, Cell.Q, atV, Nat.mul_add]
    omega

end Budget

namespace Cell
variable (s : Cell t)

theorem savings (h : 1 < s.a ∨ 1 < s.d) :
    t.n + min t.u t.v < s.D := by
  have ha := s.ha
  have hd := s.hd
  have hPQ : t.n < s.P + s.Q := s.outside
  have hp : t.u ≤ s.P := by
    unfold P
    exact (Nat.le_mul_of_pos_right _ ha).trans (Nat.le_add_right _ _)
  have hq : t.v ≤ s.Q := by
    unfold Q
    exact (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_add_left _ _)
  unfold D
  rcases h with h|h
  · have := Nat.mul_le_mul_right s.Q (show 2 ≤ s.a from h)
    have := Nat.le_mul_of_pos_left s.P hd
    omega
  · have := Nat.mul_le_mul_right s.P (show 2 ≤ s.d from h)
    have := Nat.le_mul_of_pos_left s.Q ha
    omega

theorem lower : t.threshold ≤ s.D := by
  by_cases h : 1 < s.a ∨ 1 < s.d
  · exact (t.bounds.2.trans (s.savings h).le)
  have ha := s.ha
  have hd := s.hd
  have a : s.a = 1 := by omega
  have d : s.d = 1 := by omega
  have det := s.det
  rw [a,d,one_mul] at det
  have hbc := mul_eq_zero.mp (show s.b * s.c = 0 by omega)
  rw [← s.apex_cost]
  apply t.least
  · rw [s.apex_cost, D, a, d, one_mul, one_mul]
    exact s.outside
  · rcases hbc with hb|hc
    · right; simp [Y, a, d, hb]
    · left; simp [X, a, d, hc]

end Cell

/-- Uniform sharp inequality for every table with entrywise gain cap one. -/
theorem universal {f g : I → ℝ} (h : Blocked t f g)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ i, t.threshold * (x * f i + y * g i) ≤ t.u * x + t.v * y := by
  obtain ⟨s, hs⟩ := cover t hx hy
  obtain ⟨i, hi⟩ := s.upper hx hy hs h
  refine ⟨i, ?_⟩
  rcases le_total (x * f i + y * g i) 0 with he|he
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) he).trans
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hx) (mul_nonneg (Nat.cast_nonneg _) hy))
  exact (mul_le_mul (Nat.cast_le.mpr s.lower) hi he (Nat.cast_nonneg _)).trans (s.peak _ _)

/-- Matching example with two rivals. Its direction is an actual word
of the first unaffordable cost with a unit coordinate. -/
theorem optimal (t : Budget) :
    ∃ (f g : Bool → ℝ) (m n : ℕ), Blocked t f g ∧
      (∀ i, max (f i) 0 + max (g i) 0 = 1) ∧
      (m = 1 ∨ n = 1) ∧ t.u * m + t.v * n = t.threshold ∧
      ∀ i, m * f i + n * g i = 1 := by
  obtain ⟨s, hd, h⟩ := t.endpoint
  refine ⟨s.first, s.second, s.X, s.Y, s.realizes, s.summed, h, s.apex_cost.trans hd, ?_⟩
  intro i
  cases i
  · simp only [Cell.first, Cell.second, Bool.false_eq_true, if_false, mul_one]
    rw [← s.apex.1, Cell.rising]
    ring
  · simp only [Cell.first, Cell.second, if_true, mul_one]
    rw [← s.apex.2, Cell.falling]
    ring

#print axioms Budget.bounds
#print axioms Budget.least
#print axioms Budget.endpoint
#print axioms Cell.savings
#print axioms Cell.lower
#print axioms universal
#print axioms optimal
end Replication.Shape

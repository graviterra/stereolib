import TetraStereo.Replication.ShapeThreshold

/-!
# Directional bounds for simultaneous allowances

The two endpoint cells determine all valid linear majorants of the
directional loss. The proof allows different prices on the two probes.
-/

noncomputable section
namespace Replication.Shape

variable {t : Budget}

def Budget.M (t : Budget) := (t.n - t.u) / t.v + 1
def Budget.L (t : Budget) := (t.n - t.v) / t.u + 1

def Adequate (t : Budget) (α β : ℝ) : Prop :=
  1 ≤ α + t.M * β ∧ 1 ≤ t.L * α + β

namespace Cell
variable (s : Cell t)

theorem tall : t.M ≤ s.Y ∨ t.L ≤ s.X ∨ t.n + (t.u + t.v) < s.D := by
  by_cases h : 1 < s.a ∨ 1 < s.d
  · right; right
    have ha := s.ha
    have hd := s.hd
    have hbc : 0 < s.b * s.c := by
      have det := s.det
      rcases h with h|h
      · have := Nat.le_mul_of_pos_right s.a hd
        omega
      · have := Nat.le_mul_of_pos_left s.d ha
        omega
    have hb : 0 < s.b := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hbc)
    have hc : 0 < s.c := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hbc)
    have hp : t.u + t.v ≤ s.P :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ ha) (Nat.le_mul_of_pos_right _ hb)
    have hq : t.u + t.v ≤ s.Q :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hc) (Nat.le_mul_of_pos_right _ hd)
    have out : t.n < s.P + s.Q := s.outside
    unfold D
    rcases h with h|h
    · have := Nat.mul_le_mul_right s.Q (show 2 ≤ s.a from h)
      have := Nat.le_mul_of_pos_left s.P hd
      omega
    · have := Nat.mul_le_mul_right s.P (show 2 ≤ s.d from h)
      have := Nat.le_mul_of_pos_left s.Q ha
      omega
  have ha := s.ha
  have hd := s.hd
  have a : s.a = 1 := by omega
  have d : s.d = 1 := by omega
  have det := s.det
  rw [a,d,one_mul] at det
  have hbc := mul_eq_zero.mp (show s.b * s.c = 0 by omega)
  have out := s.outside
  rw [a,d,Nat.mul_one,Nat.mul_one] at out
  rcases hbc with hb|hc
  · right; left
    simp only [Budget.L, X, a, d, one_mul]
    by_contra! hh
    have ht := Nat.mul_le_mul_left t.u
      (show (s.c + 1) ≤ (t.n - t.v) / t.u by omega)
    have := (Budget.frontier t.fv t.hu).1
    rw [hb,Nat.mul_zero] at out
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  · left
    simp only [Budget.M, Y, a, d, one_mul]
    by_contra! hh
    have ht := Nat.mul_le_mul_left t.v
      (show (1 + s.b) ≤ (t.n - t.u) / t.v by omega)
    have := (Budget.frontier t.fu t.hv).1
    rw [hc,Nat.mul_zero] at out
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega

private lemma priced {x y a b u v m : ℝ} (hv : 0 < v) (hb : 0 ≤ b)
    (hx : 1 ≤ x) (h : b * u ≤ a * v) (hc : u + v * m ≤ u * x + v * y) :
    a + m * b ≤ x * a + y * b := by
  apply le_of_mul_le_mul_left _ hv
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_right hc hb]

theorem corner {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (h : Adequate t α β) :
    1 ≤ s.X * α + s.Y * β := by
  have hx : (1 : ℝ) ≤ s.X := by
    exact_mod_cast (show 1 ≤ s.X from Nat.mul_pos s.ha (Nat.add_pos_right _ s.hd))
  have hy : (1 : ℝ) ≤ s.Y := by
    exact_mod_cast (show 1 ≤ s.Y from Nat.mul_pos s.hd (Nat.add_pos_left s.ha _))
  rcases s.tall with hm|hl|hc
  · linarith only [h.1, mul_le_mul_of_nonneg_right hx ha,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hb]
  · linarith only [h.2, mul_le_mul_of_nonneg_right hy hb,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) ha]
  · rw [← s.apex_cost] at hc
    rcases le_total (β * t.u) (α * t.v) with p|p
    · apply h.1.trans
      apply priced (Nat.cast_pos.mpr t.hv) hb hx p
      have := (Budget.frontier t.fu t.hv).2.2
      exact_mod_cast (show t.u + t.v * t.M ≤ t.u * s.X + t.v * s.Y by unfold Budget.M; omega)
    · rw [add_comm]
      apply (h.2.trans_eq (add_comm _ _)).trans
      apply priced (Nat.cast_pos.mpr t.hu) ha hy p
      have := (Budget.frontier t.fv t.hu).2.2
      exact_mod_cast (show t.v + t.u * t.L ≤ t.v * s.Y + t.u * s.X by unfold Budget.L; omega)

theorem allowance {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (h : Adequate t α β)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    s.tent x y ≤ x * α + y * β := by
  rcases le_total (s.tent x y) 0 with he|he
  · exact he.trans (add_nonneg (mul_nonneg hx ha) (mul_nonneg hy hb))
  obtain ⟨ex,ey⟩ := s.decompose x y
  have hl : s.tent x y ≤ s.rising x y := min_le_left _ _
  have hr : s.tent x y ≤ s.falling x y := min_le_right _ _
  have fx : s.X * s.tent x y ≤ x := by
    rw [X, Nat.mul_add, Nat.cast_add, add_mul, add_comm]
    exact (add_le_add (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))).trans_eq ex.symm
  have fy : s.Y * s.tent x y ≤ y := by
    rw [Y, Nat.mul_add, Nat.mul_comm s.d s.b, Nat.cast_add, add_mul, add_comm]
    exact (add_le_add (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))).trans_eq ey.symm
  linarith only [mul_le_mul_of_nonneg_right fx ha, mul_le_mul_of_nonneg_right fy hb,
    mul_le_mul_of_nonneg_right (s.corner ha hb h) he]

end Cell

#print axioms Cell.tall
#print axioms Cell.corner
#print axioms Cell.allowance
end Replication.Shape

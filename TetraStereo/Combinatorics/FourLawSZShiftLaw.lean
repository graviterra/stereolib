import TetraStereo.Combinatorics.FourLawSZShiftGap

namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)} {u v i m : ℕ}

/-- A zero midpoint at a known second moment can act as a pivot. -/
theorem move_zero (a : Aligned X Y) (vi : Visible X Y (i+m+2)) (bi : B X i ≠ 0)
    (di : D X i = D Y i) (xa : C X i = 0) (ya : C Y i = 0) :
    D X m = D Y m := by
  have h := mixed a.pairs _ _ vi
  rw [di, sub_self, mul_zero, add_zero, xa, ya, zero_mul, zero_mul, sub_self, mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left bi)

/-- Two anchors with a common ratio suffice regardless of its value. -/
theorem add_two {j : ℕ} {c : ZMod p} (a : Aligned X Y)
    (vi : Visible X Y (i+m+2)) (vj : Visible X Y (j+m+2))
    (di : D X i = D Y i) (dj : D X j = D Y j)
    (ci : C Y i = c * C X i) (cj : C Y j = c * C X j)
    (det : B X i * C X j - B X j * C X i ≠ 0) : D X m = D Y m := by
  have x := mixed a.pairs _ _ vi
  have y := mixed a.pairs _ _ vj
  rw [ci,di] at x
  rw [cj,dj] at y
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left det
  linear_combination C X j * x - C X i * y

theorem anchors {j : ℕ} (a : Aligned X Y) (vi : Visible X Y (i+j+2))
    (di : D X i = D Y i) (dj : D X j = D Y j) : C X i*C X j = C Y i*C Y j := by
  have h := mixed a.pairs _ _ vi
  rw [di,dj,sub_self,sub_self,mul_zero,mul_zero,zero_add] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left a.two)

theorem Gap.early (g : Gap X Y u v) {n : ℕ} (h : n < u+v) : D X n = D Y n :=
  sub_eq_zero.mp (g.firstD.1 _ h)

theorem Gap.missing (g : Gap X Y u v) : ¬ Visible X Y (u+v+2) := by
  intro h
  have a := g.toAligned
  apply g.firstD.2
  have e : Visible X Y (0+(u+v)+2) := by rw [zero_add];exact h
  exact sub_eq_zero.mpr (move_zero a e a.unit (g.early (by have := g.low;omega))
    (C_zero a.cx) (C_zero a.cy))

/-- The shift obstruction, with u+1 and v+1 the two odd orders. -/
theorem Gap.shift (g : Gap X Y u v) (lt : i < v) (bi : B X i ≠ 0)
    (target : Visible X Y (u+v+2+i)) : u ≤ i ∧ ¬ Visible X Y (v+2+i) := by
  have early := g.early (show i < u+v by omega)
  have eq : C X i = C Y i := sub_eq_zero.mp (g.minusC.1 _ lt)
  have nz : C X i ≠ 0 := by
    intro xi
    apply g.firstD.2
    have h : Visible X Y (i+(u+v)+2) := by rwa [show i+(u+v)+2 = u+v+2+i by omega]
    exact sub_eq_zero.mpr (move_zero g.toAligned h bi early xi (eq.symm.trans xi))
  constructor
  · by_contra! h
    have e : C X i + C Y i = 0 := g.plusC.1 _ h
    rw [← eq, ← two_mul] at e
    exact (mul_ne_zero g.two nz) e
  · intro seen
    rw [show v+2+i = i+v+2 by omega] at seen
    have e := anchors g.toAligned seen early (g.early (by have := g.low;omega))
    rw [← eq] at e
    exact g.minusC.2 (sub_eq_zero.mpr (mul_left_cancel₀ nz e))

theorem Gap.neighbors (g : Gap X Y u v) (two : B X 2 ≠ 0) (four : B X 4 ≠ 0)
    (large : 10 ≤ u+v+2) (p2 : Visible X Y (u+v+2+2)) (p4 : Visible X Y (u+v+2+4)) : False := by
  have low := g.low
  have ord := g.order
  have upper := (g.shift (by omega) two p2).1
  apply (g.shift (by omega) four p4).2
  rwa [show v+2+4 = u+v+2+2 by omega]

/-- After establishing transfer at the listed frequencies, the two-neighbor
criterion alone proves equality up to reversal. -/
theorem recover (a : Aligned X Y) (two : B X 2 ≠ 0) (four : B X 4 ≠ 0)
    (six : Visible X Y 6) (eight : Visible X Y 8)
    (cover : ∀ n, Even n → 10 ≤ n → n ≤ 2*X.card → ¬ Visible X Y n →
      Visible X Y (n+2) ∧ Visible X Y (n+4)) : X = Y ∨ X = refl Y := by
  by_contra! bad
  obtain ⟨Z, hz, r, j, g⟩ := a.gap bad.1 bad.2
  have lift (n : ℕ) (h : Visible X Y n) : Visible X Z n := by
    rcases hz with h₁|h₁
    · rw [h₁]; exact h
    · rw [h₁]; exact visible_refl _ _ h
  have ev : Even (r+j+2) := (g.evenU.add g.evenV).add (by decide)
  have miss := g.missing
  have large : 10 ≤ r+j+2 := by
    have ns : r+j+2 ≠ 6 := fun e => miss (e.symm ▸ lift _ six)
    have nk : r+j+2 ≠ 8 := fun e => miss (e.symm ▸ lift _ eight)
    have := g.low
    have := g.order
    obtain ⟨k,hk⟩ := ev
    omega
  obtain ⟨p2,p4⟩ := cover _ ev large (by have := g.high;have := g.order;omega)
    (fun h => miss (lift _ h))
  exact g.neighbors two four large (lift _ p2) (lift _ p4)

assert_kernel_only add_two
assert_kernel_only Gap.shift
assert_kernel_only recover

end
end TetraStereo.Four.Midpoint

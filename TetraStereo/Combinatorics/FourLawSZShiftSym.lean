import TetraStereo.Combinatorics.FourLawSZShiftLaw

namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)}
  {u : ZMod p} {i j : ℕ}

def dilate (u : ZMod p) (X : Finset (ZMod p)) := X.image (u * ·)

theorem scale (nu : u ≠ 0) (inv : dilate u X = X) (n : ℕ) :
    B X n = u^n * B X n ∧ C X n = u^(n+1) * C X n ∧ D X n = u^(n+2) * D X n := by
  have inj : Set.InjOn (u * ·) (↑X : Set (ZMod p)) :=
    fun _ _ _ _ h => mul_left_cancel₀ nu h
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← inv]
    unfold B dilate
    simp only [sum_image inj, ← mul_sub, mul_pow, mul_sum]
  · conv_lhs => rw [← inv]
    unfold C dilate
    simp only [sum_image inj, ← mul_sub, ← mul_add, mul_pow, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  · conv_lhs => rw [← inv]
    unfold D dilate
    simp only [sum_image inj, ← mul_sub, ← mul_add, mul_pow, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring

theorem erase (nu : u ≠ 0) (ns : u^2 ≠ 1)
    (inv : dilate u X = X) (active : B X i ≠ 0) : C X i = 0 ∧ D X i = 0 := by
  obtain ⟨b,c,d⟩ := scale nu inv i
  have ui : u^i = 1 := mul_right_cancel₀ active (b.symm.trans (one_mul _).symm)
  rw [pow_add, ui, one_mul, pow_one] at c
  rw [pow_add, ui, one_mul] at d
  constructor
  · by_contra h
    have e : u = 1 := mul_right_cancel₀ h (c.symm.trans (one_mul _).symm)
    exact ns (by rw [e,one_pow])
  · by_contra h
    exact ns (mul_right_cancel₀ h (d.symm.trans (one_mul _).symm))

/-- A single shift erases the midpoint cross term under a common symmetry. -/
theorem shift_sym (a : Aligned X Y) (nu : u ≠ 0) (ns : u^2 ≠ 1)
    (sx : dilate u X = X) (sy : dilate u Y = Y)
    (bi : B X i ≠ 0) (vis : Visible X Y (j+2+i)) : D X j = D Y j := by
  obtain ⟨cx,dx⟩ := erase nu ns sx bi
  obtain ⟨cy,dy⟩ := erase nu ns sy (show B Y i ≠ 0 by rwa [← a.pairs])
  rw [show j+2+i = i+j+2 by omega] at vis
  exact move_zero a vis bi (dx.trans dy.symm) cx cy

/-- A shift must exist only for each candidate gap, and a different shift may
be used at every gap. -/
theorem recover_sym (a : Aligned X Y) (nu : u ≠ 0) (ns : u^2 ≠ 1)
    (sx : dilate u X = X) (sy : dilate u Y = Y)
    (cover : ∀ n, Even n → 6 ≤ n → n ≤ 2*X.card →
      ∃ i, B X i ≠ 0 ∧ Visible X Y (n+i)) : X = Y ∨ X = refl Y := by
  by_contra! bad
  obtain ⟨Z,hz,r,j,g⟩ := a.gap bad.1 bad.2
  have ev : Even (r+j+2) := (g.evenU.add g.evenV).add (by decide)
  have := g.low
  have := g.order
  have := g.high
  obtain ⟨i, bi, vi⟩ := cover _ ev (by omega) (by omega)
  have e := shift_sym (j := r+j) a nu ns sx sy bi vi
  apply g.firstD.2
  rw [Pi.sub_apply]
  rcases hz with rfl|rfl
  · exact sub_eq_zero.mpr e
  · rw [D_refl]; exact sub_eq_zero.mpr e

assert_kernel_only shift_sym
assert_kernel_only recover_sym

end
end TetraStereo.Four.Midpoint

import TetraStereo.Combinatorics.FourLawYDecagon

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000


namespace Decagon
variable {p : ℕ} [Fact p.Prime] {t : ZMod p}
set_option maxHeartbeats 4000000
omit [Fact p.Prime] in
private theorem unset_put {i j : ZMod p} (w : Word p) (h : i ≠ j) :
    unset i (put j w) = put j (unset i w) := by
  funext u
  by_cases e : u = i
  · simp [unset,put,e,h]
  simp [unset,put,e]

omit [Fact p.Prime] in
private theorem up {i j : ZMod p} {w : Word p} :
    put j w i = true ↔ i = j ∨ w i = true := by simp [put]

private theorem move {f : Scalar p} (s : Stable f) {u v : Word p} (a r : ZMod p)
    (h : r ≠ 0) (e : ∀ i, u i = true ↔ v (a+i*r) = true) : f u = f v := by
  have eq : u = step a (Units.mk0 r h) v := funext fun i => Bool.eq_iff_iff.mpr (e i)
  rw [eq,s.affine]

private theorem back {a r z w : ZMod p} (nz : r ≠ 0) (e : a+z*r = w) (i : ZMod p) :
    a+i*r = w ↔ i = z := by rw [← e,add_right_inj,mul_left_inj' nz]

/-- The four nontrivial affine maps match the deletion cards. Restricting
these same maps gives a matching on all proper subsets. -/
theorem fourth (h : Eq10 t) {f : Scalar p} (hf : Order raw 4 f) (stable : Stable f) :
    f (left t) = f (right t) := by
  obtain ⟨h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35⟩ := separate h
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have ax := fifth 0 1 t (b t) (c t) hf dark
  have ay := fifth 0 1 t (b t) (d t) hf dark
  have z (i : ZMod p) : unset i dark = dark := by funext j; simp [unset,dark]
  simp (disch := assumption) only [TetraStereo.Four.diff,unset_put,z] at ax ay
  unfold Eq10 at h
  have nz0 : (t-1) ≠ 0 := sub_ne_zero.mpr h12.symm
  have a00 := back (a := 1) (z := 0) (w := 1) nz0 (by ring)
  have a01 := back (a := 1) (z := 1) (w := t) nz0 (by ring)
  have a02 := back (a := 1) (z := t) (w := (d t)) nz0 (by simp only [d]; ring)
  have a04 := back (a := 1) (z := (c t)) (w := 0) nz0 (by simp only [c]; linear_combination (1) * h)
  have nz1 : (-(b t)) ≠ 0 := neg_ne_zero.mpr h03.symm
  have a10 := back (a := b t) (z := 0) (w := (b t)) nz1 (by simp only [b]; ring)
  have a11 := back (a := b t) (z := 1) (w := 0) nz1 (by simp only [b]; ring)
  have a13 := back (a := b t) (z := (b t)) (w := (d t)) nz1 (by simp only [b,d]; linear_combination (-t^2+t-1) * h)
  have a14 := back (a := b t) (z := (c t)) (w := 1) nz1 (by simp only [b,c]; linear_combination (-t^2-1) * h)
  have nz2 : (t^2-t) ≠ 0 := (by rw [show t^2-t=t*(t-1) by ring]; exact mul_ne_zero h02.symm (sub_ne_zero.mpr h12.symm))
  have a20 := back (a := t) (z := 0) (w := t) nz2 (by ring)
  have a22 := back (a := t) (z := t) (w := (b t)) nz2 (by simp only [b]; ring)
  have a23 := back (a := t) (z := (b t)) (w := (d t)) nz2 (by simp only [b,d]; linear_combination (t-1) * h)
  have a24 := back (a := t) (z := (c t)) (w := 0) nz2 (by simp only [c]; linear_combination (t) * h)
  have nz3 : (-(d t)) ≠ 0 := neg_ne_zero.mpr h05.symm
  have a31 := back (a := t^3+1) (z := 1) (w := (b t)) nz3 (by simp only [d,b]; ring)
  have a32 := back (a := t^3+1) (z := t) (w := (d t)) nz3 (by simp only [d]; ring)
  have a33 := back (a := t^3+1) (z := (b t)) (w := t) nz3 (by simp only [d,b]; linear_combination (1-t) * h)
  have a34 := back (a := t^3+1) (z := (c t)) (w := 1) nz3 (by simp only [d,c]; linear_combination (-t) * h)
  have m1 : f (put 0 dark) = f (put 1 dark) := by
    apply move stable (1) _ nz0
    intro j
    simp only [up,a00,dark,or_comm]
  have m2 : f (put 1 dark) = f (put t dark) := by
    apply move stable (1) _ nz0
    intro j
    simp only [up,a01,dark,or_comm]
  have m3 : f (put 0 (put 1 dark)) = f (put 1 (put t dark)) := by
    apply move stable (1) _ nz0
    intro j
    simp only [up,a00,a01,dark,or_comm,or_left_comm]
  have m4 : f (put t dark) = f (put (d t) dark) := by
    apply move stable (1) _ nz0
    intro j
    simp only [up,a02,dark,or_comm]
  have m6 : f (put 1 (put t dark)) = f (put t (put (d t) dark)) := by
    apply move stable (1) _ nz0
    intro j
    simp only [up,a01,a02,dark,or_assoc,or_comm]
  have m7 : f (put 0 (put 1 (put t dark))) = f (put 1 (put t (put (d t) dark))) := by
    apply move stable (1) _ nz0
    intro j
    simp only [up,a00,a01,a02,dark,or_assoc,or_comm,or_left_comm]
  have m9 : f (put 0 (put (b t) dark)) = f (put (b t) (put (d t) dark)) := by
    apply move stable (b t) _ nz1
    intro j
    simp only [up,a10,a13,dark,or_comm,or_left_comm]
  have m10 : f (put 1 (put (b t) dark)) = f (put 0 (put (d t) dark)) := by
    apply move stable (b t) _ nz1
    intro j
    simp only [up,a11,a13,dark,or_comm,or_left_comm]
  have m13 : f (put 0 (put t (put (b t) dark))) = f (put t (put (b t) (put (d t) dark))) := by
    apply move stable (t) _ nz2
    intro j
    simp only [up,a20,a22,a23,dark,or_comm,or_left_comm]
  have m16 : f (put (c t) dark) = f (put 0 dark) := by
    apply move stable (1) _ nz0
    intro j
    simp only [up,a04,dark,or_comm]
  have m17 : f (put 0 (put (c t) dark)) = f (put 1 (put (b t) dark)) := by
    apply move stable (b t) _ nz1
    intro j
    simp only [up,a10,a14,dark,or_assoc,or_comm,or_left_comm]
  have m18 : f (put 1 (put (c t) dark)) = f (put 0 (put 1 dark)) := by
    apply move stable (b t) _ nz1
    intro j
    simp only [up,a11,a14,dark,or_comm,or_left_comm]
  have m19 : f (put 0 (put 1 (put (c t) dark))) = f (put 0 (put 1 (put t dark))) := by
    apply move stable (1) _ nz0
    intro j
    simp only [up,a00,a01,a04,dark,or_assoc,or_comm,or_left_comm]
  have m20 : f (put t (put (c t) dark)) = f (put 0 (put (b t) dark)) := by
    apply move stable (t) _ nz2
    intro j
    simp only [up,a22,a24,dark,or_assoc,or_comm,or_left_comm]
  have m21 : f (put 0 (put t (put (c t) dark))) = f (put 0 (put t (put (b t) dark))) := by
    apply move stable (t) _ nz2
    intro j
    simp only [up,a20,a22,a24,dark,or_assoc,or_comm,or_left_comm]
  have m22 : f (put 1 (put t (put (c t) dark))) = f (put 0 (put t (put (d t) dark))) := by
    apply move stable (1) _ nz0
    intro j
    simp only [up,a01,a02,a04,dark,or_assoc,or_comm,or_left_comm]
  have m23 : f (put 0 (put 1 (put t (put (c t) dark)))) = f (put 0 (put 1 (put t (put (d t) dark)))) := by
    apply move stable (1) _ nz0
    intro j
    simp only [up,a00,a01,a02,a04,dark,or_assoc,or_comm,or_left_comm]
  have m24 : f (put (b t) (put (c t) dark)) = f (put 1 (put (d t) dark)) := by
    apply move stable (b t) _ nz1
    intro j
    simp only [up,a13,a14,dark,or_assoc,or_comm,or_left_comm]
  have m25 : f (put 0 (put (b t) (put (c t) dark))) = f (put 1 (put (b t) (put (d t) dark))) := by
    apply move stable (b t) _ nz1
    intro j
    simp only [up,a10,a13,a14,dark,or_assoc,or_comm,or_left_comm]
  have m26 : f (put 1 (put (b t) (put (c t) dark))) = f (put 0 (put 1 (put (d t) dark))) := by
    apply move stable (b t) _ nz1
    intro j
    simp only [up,a11,a13,a14,dark,or_assoc,or_comm,or_left_comm]
  have m27 : f (put 0 (put 1 (put (b t) (put (c t) dark)))) = f (put 0 (put 1 (put (b t) (put (d t) dark)))) := by
    apply move stable (b t) _ nz1
    intro j
    simp only [up,a10,a11,a13,a14,dark,or_assoc,or_comm,or_left_comm]
  have m28 : f (put t (put (b t) (put (c t) dark))) = f (put 0 (put (b t) (put (d t) dark))) := by
    apply move stable (t) _ nz2
    intro j
    simp only [up,a22,a23,a24,dark,or_assoc,or_comm,or_left_comm]
  have m29 : f (put 0 (put t (put (b t) (put (c t) dark)))) = f (put 0 (put t (put (b t) (put (d t) dark)))) := by
    apply move stable (t) _ nz2
    intro j
    simp only [up,a20,a22,a23,a24,dark,or_assoc,or_comm,or_left_comm]
  have m30 : f (put 1 (put t (put (b t) (put (c t) dark)))) = f (put 1 (put t (put (b t) (put (d t) dark)))) := by
    apply move stable (t^3+1) _ nz3
    intro j
    simp only [up,a31,a32,a33,a34,dark,or_assoc,or_comm,or_left_comm]
  unfold left right shape
  linarith only [ax,ay,m1,m2,m3,m4,m6,m7,m9,m10,m13,m16,m17,m18,m19,m20,m21,m22,m23,m24,m25,m26,m27,m28,m29,m30]

theorem five (h : Eq10 t) : scans 5 (left t) = scans 5 (right t) :=
  (parity (by decide)).mpr ((one_arity (by decide) (by decide)).mp
    (fourBits_iff.mp (scalar_iff.mpr (fun _ => fourth h))))

assert_kernel_only five

end Decagon

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven

import TetraStereo.Combinatorics.FourLawYResults

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

namespace ThirtyOne
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def dark : ZMod 31 → Bool := fun _ => false
def x := put 1 (put 10 (put 20 (put 27 (put 4 dark))))
def y := put 1 (put 10 (put 20 (put 27 (put 9 dark))))

private theorem move {g : Scalar 31} (s : Stable g) {u v : ZMod 31 → Bool} (r d : ℕ)
    (h : d.Coprime 31) (e : ∀ i, u i = v (r+i*d)) : g u = g v := by
  have t : u = step r (ZMod.unitOfCoprime d h) v := funext e
  rw [t,s.affine]

/-- Move the mark at 4 to 9. All the proper subpatterns match up
to affine maps, even though the whole configurations do not. -/
theorem fourth {f : Scalar 31} (hf : Order raw 4 f) (stable : Stable f) :
    f x = f y := by
  have a := fifth 1 10 20 27 4 hf dark
  have b := fifth 1 10 20 27 9 hf dark
  have z (i : ZMod 31) : unset i dark = dark := by funext j; simp [unset,dark]
  simp only [TetraStereo.Four.diff,z] at a b
  have m0 : f (unset 1 (unset 10 (unset 20 (unset 27 (put 4 dark))))) =
      f (unset 1 (unset 10 (unset 20 (unset 27 (put 9 dark))))) := move stable 5 1 (by decide) (by decide)
  have m1 : f (put 1 (unset 10 (unset 20 (unset 27 (put 4 dark))))) =
      f (put 1 (unset 10 (unset 20 (unset 27 (put 9 dark))))) := move stable 19 13 (by decide) (by decide)
  have m2 : f (unset 1 (put 10 (unset 20 (unset 27 (put 4 dark))))) =
      f (unset 1 (put 10 (unset 20 (unset 27 (put 9 dark))))) := move stable 21 5 (by decide) (by decide)
  have m3 : f (put 1 (put 10 (unset 20 (unset 27 (put 4 dark))))) =
      f (unset 1 (put 10 (put 20 (unset 27 (put 9 dark))))) := move stable 17 24 (by decide) (by decide)
  have m4 : f (unset 1 (unset 10 (put 20 (unset 27 (put 4 dark))))) =
      f (unset 1 (unset 10 (put 20 (unset 27 (put 9 dark))))) := move stable 15 9 (by decide) (by decide)
  have m5 : f (put 1 (unset 10 (put 20 (unset 27 (put 4 dark))))) =
      f (put 1 (put 10 (unset 20 (unset 27 (put 9 dark))))) := move stable 22 18 (by decide) (by decide)
  have m6 : f (unset 1 (put 10 (put 20 (unset 27 (put 4 dark))))) =
      f (put 1 (unset 10 (put 20 (unset 27 (put 9 dark))))) := move stable 17 24 (by decide) (by decide)
  have m7 : f (put 1 (put 10 (put 20 (unset 27 (put 4 dark))))) =
      f (put 1 (put 10 (put 20 (unset 27 (put 9 dark))))) := move stable 17 24 (by decide) (by decide)
  have m8 : f (unset 1 (unset 10 (unset 20 (put 27 (put 4 dark))))) =
      f (unset 1 (unset 10 (unset 20 (put 27 (put 9 dark))))) := move stable 18 10 (by decide) (by decide)
  have m9 : f (put 1 (unset 10 (unset 20 (put 27 (put 4 dark))))) =
      f (unset 1 (put 10 (unset 20 (put 27 (put 9 dark))))) := move stable 3 6 (by decide) (by decide)
  have m10 : f (unset 1 (put 10 (unset 20 (put 27 (put 4 dark))))) =
      f (unset 1 (unset 10 (put 20 (put 27 (put 9 dark))))) := move stable 8 28 (by decide) (by decide)
  have m11 : f (put 1 (put 10 (unset 20 (put 27 (put 4 dark))))) =
      f (put 1 (put 10 (unset 20 (put 27 (put 9 dark))))) := move stable 3 6 (by decide) (by decide)
  have m12 : f (unset 1 (unset 10 (put 20 (put 27 (put 4 dark))))) =
      f (put 1 (unset 10 (unset 20 (put 27 (put 9 dark))))) := move stable 18 10 (by decide) (by decide)
  have m13 : f (put 1 (unset 10 (put 20 (put 27 (put 4 dark))))) =
      f (put 1 (unset 10 (put 20 (put 27 (put 9 dark))))) := move stable 26 14 (by decide) (by decide)
  have m14 : f (unset 1 (put 10 (put 20 (put 27 (put 4 dark))))) =
      f (unset 1 (put 10 (put 20 (put 27 (put 9 dark))))) := move stable 8 28 (by decide) (by decide)
  rw [m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14] at a
  unfold x y
  linarith only [a,b]

theorem tied : scans 5 x = scans 5 y :=
  (parity (by decide)).mpr
    ((one_arity (by decide) (by decide)).mp
      (fourBits_iff.mp (scalar_iff.mpr (fun _ => fourth))))

private def byStep (w : Word 31) (d : ZMod 31) : ℕ :=
  ∑ a : ZMod 31, if toggleBits (fun i => w (a+i*d)) [0,1,2,3,7,15] then 1 else 0

private def tableX (d : ZMod 31) : ℕ := ![0,18,16,8,16,14,14,16,12,16,12,18,16,18,18,18,14,14,14,16,18,20,16,20,16,18,14,20,20,20,22] d
private def tableY (d : ZMod 31) : ℕ := ![0,16,16,16,18,18,14,16,20,18,16,14,14,16,16,14,18,12,16,14,18,16,14,12,16,18,14,14,20,16,16] d


private theorem rowX : ∀ d, byStep x d = tableX d := by decide +kernel
private theorem rowY : ∀ d, byStep y d = tableY d := by decide +kernel

theorem counts : countBits [0,1,2,3,7,15] x = 492 ∧
    countBits [0,1,2,3,7,15] y = 476 := by
  change (∑ d, byStep x d) = 492 ∧ (∑ d, byStep y d) = 476
  simp only [rowX,rowY]
  decide +kernel

theorem different : x ∉ views y := by
  intro a
  have eq := (one_arity (by decide : Even 6) (by decide)).mpr (view_eq a 6)
  have h : negative [0,1,2,3,7,15] x = negative [0,1,2,3,7,15] y :=
    congrFun eq ⟨[1,2,3,7,15],rfl⟩
  have left := (countBits_spec [0,1,2,3,7,15] x).symm.trans counts.1
  have right := (countBits_spec [0,1,2,3,7,15] y).symm.trans counts.2
  exact (by decide : (492 : ℕ) ≠ 476) ((left.symm.trans h).trans right)

theorem six_needed : 6 ≤ orderAt 31 := lower tied different

assert_kernel_only tied
assert_kernel_only counts
assert_kernel_only different
assert_kernel_only six_needed
#print axioms six_needed
end ThirtyOne

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven

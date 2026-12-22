import TetraStereo.Combinatorics.FourLawYThirtyOne

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

namespace FortyOne
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def dark : ZMod 41 → Bool := fun _ => false
def x := put 1 (put 19 (put 35 (put 36 (put 32 dark))))
def y := put 1 (put 19 (put 35 (put 36 (put 5 dark))))

private theorem move {g : Scalar 41} (s : Stable g) {u v : ZMod 41 → Bool} (r d : ℕ)
    (h : d.Coprime 41) (e : ∀ i, u i = v (r+i*d)) : g u = g v := by
  have t : u = step r (ZMod.unitOfCoprime d h) v := funext e
  rw [t,s.affine]

/-- Move the mark at 32 to 5. All the proper subpatterns match up
to affine maps, even though the whole configurations do not. -/
theorem fourth {f : Scalar 41} (hf : Order raw 4 f) (stable : Stable f) :
    f x = f y := by
  have a := fifth 1 19 35 36 32 hf dark
  have b := fifth 1 19 35 36 5 hf dark
  have z (i : ZMod 41) : unset i dark = dark := by funext j; simp [unset,dark]
  simp only [TetraStereo.Four.diff,z] at a b
  have m0 : f (unset 1 (unset 19 (unset 35 (unset 36 (put 32 dark))))) =
      f (unset 1 (unset 19 (unset 35 (unset 36 (put 5 dark))))) := move stable 14 1 (by decide) (by decide)
  have m1 : f (put 1 (unset 19 (unset 35 (unset 36 (put 32 dark))))) =
      f (put 1 (unset 19 (unset 35 (unset 36 (put 5 dark))))) := move stable 26 16 (by decide) (by decide)
  have m2 : f (unset 1 (put 19 (unset 35 (unset 36 (put 32 dark))))) =
      f (unset 1 (put 19 (unset 35 (unset 36 (put 5 dark))))) := move stable 35 20 (by decide) (by decide)
  have m3 : f (put 1 (put 19 (unset 35 (unset 36 (put 32 dark))))) =
      f (unset 1 (put 19 (unset 35 (put 36 (put 5 dark))))) := move stable 34 26 (by decide) (by decide)
  have m4 : f (unset 1 (unset 19 (put 35 (unset 36 (put 32 dark))))) =
      f (unset 1 (unset 19 (put 35 (unset 36 (put 5 dark))))) := move stable 13 10 (by decide) (by decide)
  have m5 : f (put 1 (unset 19 (put 35 (unset 36 (put 32 dark))))) =
      f (put 1 (put 19 (unset 35 (unset 36 (put 5 dark))))) := move stable 34 26 (by decide) (by decide)
  have m6 : f (unset 1 (put 19 (put 35 (unset 36 (put 32 dark))))) =
      f (put 1 (unset 19 (put 35 (unset 36 (put 5 dark))))) := move stable 27 31 (by decide) (by decide)
  have m7 : f (put 1 (put 19 (put 35 (unset 36 (put 32 dark))))) =
      f (put 1 (put 19 (unset 35 (put 36 (put 5 dark))))) := move stable 34 26 (by decide) (by decide)
  have m8 : f (unset 1 (unset 19 (unset 35 (put 36 (put 32 dark))))) =
      f (unset 1 (unset 19 (unset 35 (put 36 (put 5 dark))))) := move stable 3 18 (by decide) (by decide)
  have m9 : f (put 1 (unset 19 (unset 35 (put 36 (put 32 dark))))) =
      f (put 1 (unset 19 (unset 35 (put 36 (put 5 dark))))) := move stable 37 40 (by decide) (by decide)
  have m10 : f (unset 1 (put 19 (unset 35 (put 36 (put 32 dark))))) =
      f (unset 1 (put 19 (put 35 (unset 36 (put 5 dark))))) := move stable 40 37 (by decide) (by decide)
  have m11 : f (put 1 (put 19 (unset 35 (put 36 (put 32 dark))))) =
      f (unset 1 (put 19 (put 35 (put 36 (put 5 dark))))) := move stable 40 37 (by decide) (by decide)
  have m12 : f (unset 1 (unset 19 (put 35 (put 36 (put 32 dark))))) =
      f (unset 1 (unset 19 (put 35 (put 36 (put 5 dark))))) := move stable 27 31 (by decide) (by decide)
  have m13 : f (put 1 (unset 19 (put 35 (put 36 (put 32 dark))))) =
      f (put 1 (put 19 (put 35 (unset 36 (put 5 dark))))) := move stable 21 25 (by decide) (by decide)
  have m14 : f (unset 1 (put 19 (put 35 (put 36 (put 32 dark))))) =
      f (put 1 (unset 19 (put 35 (put 36 (put 5 dark))))) := move stable 27 31 (by decide) (by decide)
  rw [m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14] at a
  unfold x y
  linarith only [a,b]

theorem tied : scans 5 x = scans 5 y :=
  (parity (by decide)).mpr
    ((one_arity (by decide) (by decide)).mp
      (fourBits_iff.mp (scalar_iff.mpr (fun _ => fourth))))

private def byStep (w : Word 41) (d : ZMod 41) : ℕ :=
  ∑ a : ZMod 41, if toggleBits (fun i => w (a+i*d)) [0,1,2,4,11,13] then 1 else 0

private def tableX (d : ZMod 41) : ℕ := ![0,20,20,20,18,20,16,24,14,18,18,22,20,20,14,18,20,14,22,18,20,20,14,14,14,20,18,18,20,20,22,18,18,14,24,12,20,18,20,16,20] d
private def tableY (d : ZMod 41) : ℕ := ![0,20,22,18,18,20,16,20,12,16,22,22,22,22,16,18,22,16,20,20,18,18,16,16,8,22,18,20,22,22,22,18,16,16,20,20,20,22,18,18,20] d


private theorem rowX : ∀ d, byStep x d = tableX d := by decide +kernel
private theorem rowY : ∀ d, byStep y d = tableY d := by decide +kernel

theorem counts : countBits [0,1,2,4,11,13] x = 736 ∧
    countBits [0,1,2,4,11,13] y = 752 := by
  change (∑ d, byStep x d) = 736 ∧ (∑ d, byStep y d) = 752
  simp only [rowX,rowY]
  decide +kernel

theorem different : x ∉ views y := by
  intro a
  have eq := (one_arity (by decide : Even 6) (by decide)).mpr (view_eq a 6)
  have h : negative [0,1,2,4,11,13] x = negative [0,1,2,4,11,13] y :=
    congrFun eq ⟨[1,2,4,11,13],rfl⟩
  have left := (countBits_spec [0,1,2,4,11,13] x).symm.trans counts.1
  have right := (countBits_spec [0,1,2,4,11,13] y).symm.trans counts.2
  exact (by decide : (736 : ℕ) ≠ 752) ((left.symm.trans h).trans right)

theorem six_needed : 6 ≤ orderAt 41 := lower tied different

assert_kernel_only tied
assert_kernel_only counts
assert_kernel_only different
assert_kernel_only six_needed
#print axioms six_needed
end FortyOne

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven

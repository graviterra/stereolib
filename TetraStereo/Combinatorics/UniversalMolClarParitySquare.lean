import TetraStereo.Combinatorics.UniversalMolClarParitySublevel

/-! # The obstruction in coefficient coordinates -/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {D : Type*} [Fintype D] {r : D} {W : Axes r → Readout D}
  {A : Space (Axes r) ≃L[ℝ] Space (Axes r)} {y : Space (Axes r)}

def square (W : Axes r → Readout D) (z : Space (Axes r)) : Space (Axes r) :=
  fun i => (W i).read (emit r z)

theorem square_smooth (W : Axes r → Readout D) : ContDiff ℝ 1 (square W) :=
  contDiff_pi.mpr fun i => (W i).smooth.comp (emit_smooth r)

theorem square_scale (W : Axes r → Readout D) (z : Space (Axes r)) (t : ℝ) :
    square W (t • z) = (t * t) • square W z := by
  funext i
  simp [square,map_smul,Readout.scale_real]

theorem square_fold (W : Axes r → Readout D) (s : Drop r)
    (z : Space (Axes r)) (e : z (mark s) = 0) :
    square W (twist (mirrors s) z) = square W z := by
  funext i
  exact (congrArg (W i).read (twist_conj e)).trans ((W i).real _)

theorem square_turn (W : Axes r → Readout D) (s : Drop r)
    (z : Space (Axes r)) (e : z (root r) = 0) :
    ∃ w, w (root r) = 0 ∧ w (mark s) = 0 ∧ square W w = square W z := by
  obtain ⟨w,u,a,b,p,f⟩ := reorient s e
  refine ⟨w,a,b,?_⟩
  funext i
  simp [square,f,Readout.scale,p]

theorem every_channel (d : HasFDerivAt (square W) A.toContinuousLinearMap y)
    (i : Axes r) : W i ≠ silent D := by
  intro e
  let L : Space (Axes r) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h : L ∘ square W = fun _ => 0 := by
    funext z
    change (W i).read (emit r z) = 0
    rw [e]
    rfl
  have g := L.hasFDerivAt.comp y d
  rw [h] at g
  have u := g.unique (hasFDerivAt_const 0 y)
  have k := DFunLike.congr_fun u (A.symm (axis i))
  change A (A.symm (axis i)) i = 0 at k
  simp [axis] at k

theorem square_obstruction (s : Drop r) (n : 3 ≤ Fintype.card D)
    (d : HasFDerivAt (square W) A.toContinuousLinearMap y)
    (p : y ∈ positive (Axes r))
    (live : ∀ a, a ≠ 0 → 0 < (W (root r)).read a)
    (uniq : ∀ z, square W z = square W y → Aligned (emit r y) (emit r z)) : False := by
  obtain ⟨M,b⟩ := (W (root r)).bounded r live (square W y (root r))
  exact no_quadratic (square_smooth W) d p
    (fun z c e => oriented p c (uniq z e)) (square_scale W y) (live _ (emit_nonzero p))
    b (by exact Sum.inr_ne_inl) (root_clear s) (mark_clear s)
    (many_mirrors s n) (square_fold W s) (square_turn W s)

assert_kernel_only square_obstruction
assert_kernel_only every_channel
end
end TetraStereo.Clar.Parity

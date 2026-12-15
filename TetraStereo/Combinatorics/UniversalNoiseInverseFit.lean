import TetraStereo.Combinatorics.UniversalNoiseInverseScalar

/-! # Every strictly positive triple is the diagonal profile of some ideal ring

The common bond length and angle are fitted together. All three entries
are squared distances. The free scale s is the squared bond length.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
open HexagonStrip Set
noncomputable section
variable {a b c s q t u p : ℝ}

def FitsRing (v : Reading) (s q : ℝ) : Prop :=
  0 < s ∧ 1 < q ∧ ∃ x, Cycle q x ∧ ∀ i, s * obs x i = v i

theorem fits_iff {v : Reading} (hs : 0 < s) (lo : 1 < q) :
    FitsRing v s q ↔ Feasible q (v 0/s) (v 1/s) (v 2/s) := by
  rw [feasible_iff lo (fun i => v i/s)]
  constructor
  · rintro ⟨_,_,x,h,m⟩
    exact ⟨x,h,funext fun i => (eq_div_iff hs.ne').mpr ((mul_comm _ _).trans (m i))⟩
  rintro ⟨x,h,m⟩
  exact ⟨hs,lo,x,h,fun i => (mul_comm _ _).trans ((eq_div_iff hs.ne').mp (congrFun m i))⟩

theorem normalize (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : 0 < s) (hi : q ≤ 3) (d : s*(q+1) = level a b c)
    (g : gram a b c (s*(q-1)) = a*b*c) :
    Feasible q (a/s) (b/s) (c/s) := by
  have lin := level_line a b c
  obtain ⟨x,y,z⟩ := slacks a b c
  rw [← d] at x y z lin
  refine ⟨hi,.inr ⟨div_pos ha hs,div_pos hb hs,div_pos hc hs,?_,?_,?_,?_,?_⟩⟩
  · field_simp
    linarith only [x]
  · field_simp
    linarith only [y]
  · field_simp
    linarith only [z]
  · unfold gram at g
    field_simp
    linarith only [g]
  dsimp only
  field_simp
  linarith only [lin]

theorem invert {v : Reading} (pos : ∀ i, 0 < v i)
    (ht : 0 < t) (big : 2*t ≤ level (v 0) (v 1) (v 2))
    (g : gram (v 0) (v 1) (v 2) t = v 0*v 1*v 2) :
    let d := level (v 0) (v 1) (v 2)
    FitsRing v ((d-t)/2) ((d+t)/(d-t)) := by
  let d := level (v 0) (v 1) (v 2)
  change 2*t ≤ d at big
  have den : 0 < d-t := by linarith
  have hs : 0 < (d-t)/2 := by positivity
  have lo : 1 < (d+t)/(d-t) := (lt_div_iff₀ den).mpr (by linarith)
  have hi : (d+t)/(d-t) ≤ 3 := (div_le_iff₀ den).mpr (by linarith)
  have f : (d-t)/2*((d+t)/(d-t)+1) = d := by field_simp; ring
  have e : (d-t)/2*((d+t)/(d-t)-1) = t := by field_simp; ring
  exact (fits_iff hs lo).mpr (normalize (pos 0) (pos 1) (pos 2) hs hi f (by rw [e,g]))

theorem image_positive (v : Reading) : (∃ s q, FitsRing v s q) ↔ ∀ i, 0 < v i := by
  constructor
  · rintro ⟨s,q,hs,lo,x,h,m⟩ i
    rw [← m i,← obs_halves]
    exact mul_pos hs (h.frame.positive lo i)
  intro pos
  obtain ⟨t,ht,b,g⟩ := gram_root (pos 0) (pos 1) (pos 2)
  exact ⟨_,_,invert pos ht b g⟩

assert_kernel_only fits_iff
assert_kernel_only normalize
assert_kernel_only invert
assert_kernel_only image_positive
end
end TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse

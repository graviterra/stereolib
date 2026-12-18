import TetraStereo.Combinatorics.UniversalMolResonancePhaseRays
import TetraStereo.Combinatorics.UniversalMolResonancePhaseHigh
import TetraStereo.Combinatorics.UniversalMolResonancePhaseUpper

/-!
# Field widths from seven rays and three triplet trials

The fixed-vector lower bounds are needed only in the two lowest spin
sectors. Once the active spin-two line is known each comparison is a
linear inequality on one cone. The same inequalities handle the faces.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

set_option maxHeartbeats 3000000
/-- Quantitative separation of the three adjacent crossing fields.
The first field is signed. Its sign distinguishes a singlet at zero
field from a triplet already favored at zero field. -/
theorem widths (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    13*(x+y+z)/28 ≤ low x y z 2 - low x y z 1 ∧
    (x+y+z)/16 ≤ (low x y z 2 - low x y z 1) - (low x y z 1 - low x y z 0) ∧
    z/6 ≤ (low x y z 3 - low x y z 2) - (low x y z 2 - low x y z 1) := by
  obtain ⟨a,b,c,h0,u0,v0,w0,r0,s0,t0,k0⟩ := rays0 x y z
  obtain ⟨d,e,f,h1,u1,v1,w1,r1,s1,t1,k1⟩ := rays1 x y z
  unfold Form at u0 v0 w0 r0 s0 t0 k0 u1 v1 w1 r1 s1 t1 k1 h0 h1
  rw [spin_three,spin_two x y z hz]
  rcases cone_cases x y z with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · have q2 : min ((x-y)/2) (min ((y-x)/2) (x+y/2-z/2)) = (x-y)/2 := by
      apply min_eq_left; apply le_min <;> linarith only [p,q]
    rw [q2]
    have u := upperA x y z
    have h01 : 0 ≤ Form (a+1/4) (b+3/2) (c+2) x y z := by
      apply coneA hx hy hz p q
      · unfold Form; linarith only [u0]
      · unfold Form; linarith only [v0]
      · unfold Form; linarith only [w0]
      · unfold Form; linarith only [r0]
    have h23 : 0 ≤ Form d (e+3/2) (f+4/3) x y z := by
      apply coneA hx hy hz p q
      · unfold Form; linarith only [u1]
      · unfold Form; linarith only [v1]
      · unfold Form; linarith only [w1]
      · unfold Form; linarith only [r1]
    have h12 : 0 ≤ Form (-13/224) (15/224) (127/224) x y z := by
      apply coneA hx hy hz p q <;> norm_num [Form]
    unfold Form at h01 h23 h12
    exact ⟨by linarith only [h12,u], by linarith only [h01,u,h0], by linarith only [h23,h1]⟩
  · have q2 : min ((x-y)/2) (min ((y-x)/2) (x+y/2-z/2)) = (y-x)/2 := by
      rw [min_eq_left (show (y-x)/2 ≤ x+y/2-z/2 by linarith only [q])]
      apply min_eq_right; linarith only [p]
    rw [q2]
    have u := upperB x y z
    have h01 : 0 ≤ Form (a+257/112) (b-9/16) (c+31/16) x y z := by
      apply coneB hx hy hz p q
      · unfold Form; linarith only [s0]
      · unfold Form; linarith only [t0]
      · unfold Form; linarith only [w0]
      · unfold Form; linarith only [r0]
    have h23 : 0 ≤ Form (d+2) (e-1/2) (f+4/3) x y z := by
      apply coneB hx hy hz p q
      · unfold Form; linarith only [s1]
      · unfold Form; linarith only [t1]
      · unfold Form; linarith only [w1]
      · unfold Form; linarith only [r1]
    have h12 : 0 ≤ Form (13/28) (-13/28) (15/28) x y z := by
      apply coneB hx hy hz p q <;> norm_num [Form]
    unfold Form at h01 h23 h12
    exact ⟨by linarith only [h12,u], by linarith only [h01,u,h0], by linarith only [h23,h1]⟩
  · have q2 : min ((x-y)/2) (min ((y-x)/2) (x+y/2-z/2)) = x+y/2-z/2 := by
      rw [min_eq_right (show x+y/2-z/2 ≤ (y-x)/2 by linarith only [q])]
      apply min_eq_right; linarith only [p]
    rw [q2]
    have u := upperC x y z
    have h01 : 0 ≤ Form (a-17/16) (b-9/16) (c+149/48) x y z := by
      apply coneC hx hy hz p q
      · unfold Form; linarith only [k0]
      · unfold Form; linarith only [t0]
      · unfold Form; linarith only [w0]
      · unfold Form; linarith only [v0]
    have h23 : 0 ≤ Form (d-1) (e-1/2) (f+7/3) x y z := by
      apply coneC hx hy hz p q
      · unfold Form; linarith only [k1]
      · unfold Form; linarith only [t1]
      · unfold Form; linarith only [w1]
      · unfold Form; linarith only [v1]
    have h12 : 0 ≤ Form (-13/28) (-13/28) (73/84) x y z := by
      apply coneC hx hy hz p q <;> norm_num [Form]
    unfold Form at h01 h23 h12
    exact ⟨by linarith only [h12,u], by linarith only [h01,u,h0], by linarith only [h23,h1]⟩

assert_kernel_only widths
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

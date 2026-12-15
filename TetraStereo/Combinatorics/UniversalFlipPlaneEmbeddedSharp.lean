import TetraStereo.Combinatorics.UniversalFlipPlaneEmbeddedClearance

/-!
# A sharp family for opposite bond clearance

The three opposite pairs of a disphenoid are assigned squared lengths
L, l and d. For L-l ≤ d ≤ L+l, the AB and CD midpoints realize the
uniform lower bound on the squared separation of opposite bonds.
-/

namespace TetraStereo.Combinatorics.Universal.FlipPlane

open HexagonStrip Set
noncomputable section

def disphenoid (m n z : ℝ) : Pose :=
  ![!₂[m,n,z],!₂[-m,-n,z],!₂[m,-n,-z],!₂[-m,n,-z]]

private theorem dimensions_disphenoid (m n z : ℝ) :
    let p := disphenoid m n z
    ‖p 0-p 1‖^2 = 4*(m^2+n^2) ∧ ‖p 1-p 2‖^2 = 4*(m^2+z^2) ∧
    ‖p 2-p 3‖^2 = 4*(m^2+n^2) ∧ ‖p 3-p 0‖^2 = 4*(m^2+z^2) ∧
    ‖p 0-p 2‖^2 = 4*(n^2+z^2) ∧ ‖p 1-p 3‖^2 = 4*(n^2+z^2) ∧
    ‖p 0 + (1/2:ℝ) • (p 1-p 0) - (p 2 + (1/2:ℝ) • (p 3-p 2))‖^2 = 4*z^2 := by
  simp only [normXYZ]
  simp [disphenoid]
  repeat' apply And.intro
  all_goals ring

variable {l L d : ℝ}

/-- Sharp clearance for a common squared diagonal length between the
spread and the sum of the two edge bounds. The square roots describe
Cartesian coordinates, with zero allowed at the boundaries. -/
theorem clearance_attained (order : l ≤ L) (lo : L-l ≤ d) (hi : d ≤ L+l) :
    ∃ p : Pose, Fits l L d d d d p ∧
      ‖p 0 + (1/2:ℝ) • (p 1-p 0) - (p 2 + (1/2:ℝ) • (p 3-p 2))‖^2 =
        (d-(L-l))/2 := by
  let m := Real.sqrt ((L+l-d)/8)
  let n := Real.sqrt ((L+d-l)/8)
  let z := Real.sqrt ((l+d-L)/8)
  have hm : m^2 = (L+l-d)/8 := Real.sq_sqrt (by linarith only [hi])
  have hn : n^2 = (L+d-l)/8 := Real.sq_sqrt (by linarith only [lo,order])
  have hz : z^2 = (l+d-L)/8 := Real.sq_sqrt (by linarith only [lo])
  have a : 4*(m^2+n^2) = L := by linarith only [hm,hn]
  have b : 4*(m^2+z^2) = l := by linarith only [hm,hz]
  have c : 4*(n^2+z^2) = d := by linarith only [hn,hz]
  obtain ⟨ab,bc,cd,da,ac,bd,mid⟩ := dimensions_disphenoid m n z
  refine ⟨disphenoid m n z,?_,mid.trans (by linarith only [hz])⟩
  simp [Fits,ab,bc,cd,da,ac,bd,a,b,c,order]

assert_kernel_only clearance_attained

end
end TetraStereo.Combinatorics.Universal.FlipPlane

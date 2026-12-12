import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.Combinatorics.SharedTetherParity
import TetraStereo.KernelOnly

/-! # Local tetrahedral projections and a forced contact on odd cycles

Distances are measured in ångströms. Transverse displacements below already
include the height factor. The two hydrogens on a methylene are indistinguishable.
The last lemmas use only their projections in the common frame of a Z alkene.
-/

namespace TetraStereo.Combinatorics.TetherHydrogenContact

open scoped InnerProductSpace
open SharedTetherParity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In a closed sign walk, every proposed marking disagrees with at least one
edge of odd transport. The two marks on the ends of a tether use opposite
settings. Thus a disagreement means equal transverse signs at the alkene. -/
theorem odd_mismatch (marks : Heights) (transport : List Bool)
    (same : transport.length = (cycleRead marks).length)
    (odd : parity transport = true) :
    ∃ i : Nat, i < transport.length ∧ transport[i]? ≠ (cycleRead marks)[i]? := by
  by_contra! h
  have equal : transport = cycleRead marks := by
    apply List.ext_getElem
    · exact same
    intro i hi hj
    simpa [hi, hj] using h i hi
  have even := ((mem_cycle_image_iff transport).mp ⟨marks, equal.symm⟩).2
  simp [odd] at even

/-- For P=P₀±p and Q=Q₀±q with D=Q₀−P₀, these are the two tetrahedral
bond dots at each end. The positive-setting projections have opposite
deviations, so the two lower axial readings occur on opposite settings. -/
theorem opposite_projections (u v p q D : V)
    (hu : ‖u‖ = 1) (hpq : ‖p‖ = ‖q‖)
    (plus : ‖D + (q-p)‖ = 3/2) (minus : ‖D - (q-p)‖ = 3/2)
    (rp : ⟪(-(3/4) : ℝ) • u - p, D + (q-p)⟫_ℝ = -3/4)
    (rm : ⟪(-(3/4) : ℝ) • u + p, D - (q-p)⟫_ℝ = -3/4)
    (lp : ⟪(3/4 : ℝ) • v - q, -(D + (q-p))⟫_ℝ = -3/4)
    (lm : ⟪(3/4 : ℝ) • v + q, -(D - (q-p))⟫_ℝ = -3/4) :
    ⟪u,D⟫_ℝ = ⟪v,D⟫_ℝ ∧ ⟪u,q-p⟫_ℝ = -⟪v,q-p⟫_ℝ ∧
    2/3 ≤ ⟪u,D⟫_ℝ / (3/2) ∧ ⟪u,D⟫_ℝ / (3/2) < 884437311/1000000000 := by
  have sqP := norm_add_sq_real D (q-p)
  have sqM := norm_sub_sq_real D (q-p)
  rw [plus] at sqP
  rw [minus] at sqM
  have orth : ⟪D,q-p⟫_ℝ = 0 := by linarith only [sqP, sqM]
  have sq : ‖D‖^2 + ‖q-p‖^2 = 9/4 := by linarith only [sqP, sqM]
  have pW : ⟪p,q-p⟫_ℝ = -(‖q-p‖^2 / 2) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, hpq]
    rw [real_inner_comm p q]
    ring
  have qW : ⟪q,q-p⟫_ℝ = ‖q-p‖^2 / 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, hpq]
    ring
  have pqD : ⟪p,D⟫_ℝ = ⟪q,D⟫_ℝ := by
    rw [real_inner_comm, inner_sub_left] at orth
    linarith
  simp only [inner_neg_right, inner_add_left, inner_sub_left, real_inner_smul_left] at rp rm lp lm
  rw [inner_add_right, inner_add_right] at rp lp
  rw [inner_sub_right _ D (q-p), inner_sub_right _ D (q-p)] at rm lm
  have mean : (3/4 : ℝ) * ⟪u,D⟫_ℝ = 3/4 + ‖q-p‖^2 / 2 := by
    linarith only [rp, rm, pW]
  have ud := real_inner_le_norm u D
  rw [hu, one_mul] at ud
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [mean, lp, lm, qW]
  · linarith only [rp, rm, lp, lm, pqD]
  · linarith only [mean, sq_nonneg ‖q-p‖]
  · by_contra! bad
    have large : 0 ≤ ‖D‖ - (3/2 : ℝ) * (884437311/1000000000) := by linarith
    nlinarith only [large, sq_nonneg (‖D‖ - (3/2 : ℝ) * (884437311/1000000000)), bad, mean, sq]

/-- Axial projections of a regular tetrahedron sum to zero and their
squares sum to 4/3. One is −1/2. If the outgoing carbon has the smaller
reading q, one of the two hydrogen projections points inward this far. -/
theorem inward_hydrogen (q x y : ℝ) (low : 1/3 ≤ q)
    (high : q ≤ 884437311/1000000000) (total : q+x+y = 1/2)
    (energy : q^2+x^2+y^2 = 13/12) :
    x ≤ -(5292705/10000000) ∨ y ≤ -(5292705/10000000) := by
  by_contra! h
  have pos := mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  have chord := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)
  nlinarith only [pos, chord, high, low, energy, total, congrArg (· ^ 2) total,
    congrArg (q * ·) total]

/-- Squared H···H distance for two inward C–H directions on a Z pair.
p,r are the inward axial components. The transverse components have a
common projection (p+2/3)/√3, (r+2/3)/√3 along the shared displacement.
y and w are those projections multiplied by √3. -/
theorem short_contact (p r y w z t : ℝ)
    (hp : 5292705/10000000 ≤ p) (hr : 5292705/10000000 ≤ r)
    (hy : y = p + 2/3) (hw : w = r + 2/3)
    (first : p^2 + y^2/3 + z^2 = 1) (second : r^2 + w^2/3 + t^2 = 1) :
    (284/100 - 109/100 * (p+r))^2 + (109/100)^2 * ((y-w)^2/3 + (z-t)^2) <
      (1999658/1000000 : ℝ)^2 := by
  have sum : 2 * (5292705/10000000 : ℝ) + 4/3 ≤ y+w := by linarith only [hp,hr,hy,hw]
  have ys := sq_nonneg (y+w - (2 * (5292705/10000000 : ℝ) + 4/3))
  nlinarith only [hp, hr, sum, ys, first, second, sq_nonneg (z+t), sq_nonneg (p-r)]

assert_kernel_only TetraStereo.Combinatorics.TetherHydrogenContact.odd_mismatch
assert_kernel_only TetraStereo.Combinatorics.TetherHydrogenContact.opposite_projections
assert_kernel_only TetraStereo.Combinatorics.TetherHydrogenContact.inward_hydrogen
assert_kernel_only TetraStereo.Combinatorics.TetherHydrogenContact.short_contact

end TetraStereo.Combinatorics.TetherHydrogenContact

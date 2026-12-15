import TetraStereo.Combinatorics.UniversalHingeSpatial

/-! # A simultaneous witness for all complete-graph tests

Distinct positive parameters on the cubic moment curve give a placement
with no coincident points, collinear triples, coplanar quadruples or
orthogonal chords. Positivity is used only for the last assertion. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type}

def moment (t : ℝ) : V := !₂[t,t^2,t^3]

theorem moment_pair {a b : ℝ} (ab : a ≠ b) :
    (moment b - moment a) 0 ≠ 0 := by
  simpa [moment] using sub_ne_zero.mpr ab.symm

theorem moment_triple {a b c : ℝ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (cp (moment b-moment a) (moment c-moment a)) 2 ≠ 0 := by
  have e : (cp (moment b-moment a) (moment c-moment a)) 2 = (b-a)*(c-a)*(c-b) := by
    simp [cp,moment]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab.symm) (sub_ne_zero.mpr ac.symm))
    (sub_ne_zero.mpr bc.symm)

theorem moment_skew {a b c d : ℝ} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Skew (moment a) (moment b) (moment c) (moment d) := by
  have e : det (moment b-moment a) (moment c-moment a) (moment d-moment a) =
      (b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c) := by
    simp [det,moment]
    ring
  rw [Skew,e]
  simp [sub_eq_zero,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]

theorem moment_dot {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ab : a ≠ b) (cd : c ≠ d) : ⟪moment b-moment a,moment d-moment c⟫_ℝ ≠ 0 := by
  have e : ⟪moment b-moment a,moment d-moment c⟫_ℝ =
      (b-a)*(d-c)*(1+(b+a)*(d+c)+(b^2+b*a+a^2)*(d^2+d*c+c^2)) := by
    simp [moment,PiLp.inner_apply,Fin.sum_univ_succ]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab.symm) (sub_ne_zero.mpr cd.symm))
    (by positivity)

def rankLabel [Fintype I] (i : I) : ℝ := ((Fintype.equivFin I i).val:ℝ)+1

theorem rankLabel_pos [Fintype I] (i : I) : 0 < rankLabel i := by
  unfold rankLabel
  positivity

theorem rankLabel_ne [Fintype I] {i j : I} (h : i ≠ j) : rankLabel i ≠ rankLabel j := by
  intro e
  exact h ((Fintype.equivFin I).injective (Fin.ext (Nat.cast_injective (add_right_cancel e))))

assert_kernel_only moment_pair
assert_kernel_only moment_triple
assert_kernel_only moment_skew
assert_kernel_only moment_dot
assert_kernel_only rankLabel_pos
assert_kernel_only rankLabel_ne
end
end TetraStereo.Combinatorics.Universal.Hinge

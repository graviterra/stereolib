import TetraStereo.Combinatorics.UniversalMolClarSixPureScalar
import TetraStereo.Combinatorics.UniversalMolClarSixPureGram

/-! # One supplementary Pauli expectation for every real pure target

The competitor can be an arbitrary mixed total singlet. No
normalization or column-count bound is required. A second
common-axis table removes even the support assumption.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Six.Pure Matching Quantum Inertia Support
open scoped Classical
noncomputable section

variable {r : ℕ} {a : Coeff G.edge} {b : Fin r → Coeff G.edge}
  {A : Ens (Bits Idx) r} {f : Bits Idx → ℂ}

theorem Consistent.exact (h : Consistent a b) (t : Uses A b) (n : gap a b P R = 0) :
    gram (vector (synthesize a)) = gram A := by
  have x : Uses (vector (synthesize a)) (fun _ => a) := fun _ => rfl
  exact (gram_iff Patch50.chart x t).mpr (h.toBalanced.matrix (h.vanish n))

/-- X on right sites 12 and 19, Z on right sites 0 and 17. -/
def probe := extraWord 7

theorem probe_sites : probe = labels {Sum.inr 12,Sum.inr 19} {Sum.inr 0,Sum.inr 17} := by
  rw [probe,extraWord,observation]
  congr 1

theorem weight_four : weight probe = 4 := by
  rw [probe,extra_weight]
  rfl

theorem one_moment (u : RealVec f) (t : Drawn G.edge (vector f))
    (h : Drawn G.edge A) (z : SameZ (vector f) A)
    (w : read (vector f) (matrix probe) = read A (matrix probe)) : gram (vector f) = gram A := by
  obtain ⟨a,rfl⟩ := drawn_vector.mp t
  obtain ⟨b,k⟩ := h
  apply (of_z (b := b) k u z).exact k
  have e := scalar (b := b) u k z
  rw [probe] at w
  rw [w,sub_self] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (by norm_num))

theorem pure_singlet (u : RealVec f) (t : Drawn G.edge (vector f))
    (h : TotalSinglet A) (z : SameZ (vector f) A)
    (w : read (vector f) (matrix probe) = read A (matrix probe)) : gram (vector f) = gram A :=
  one_moment u t (t.confine Patch50.chart h z) z w

theorem pure_axes (u : RealVec f) (t : Drawn G.edge (vector f))
    (z : SameZ (vector f) A) (x : SameX (vector f) A)
    (w : read (vector f) (matrix probe) = read A (matrix probe)) : gram (vector f) = gram A :=
  one_moment u t (t.confine_x Patch50.chart z x) z w

assert_kernel_only probe_sites
assert_kernel_only weight_four
assert_kernel_only one_moment
assert_kernel_only pure_singlet
assert_kernel_only pure_axes
end
end TetraStereo.Clar.Patch50.Rigidity

import TetraStereo.Combinatorics.UniversalMolResonanceExchange

/-!
# The energy variance is the sum of four squared alternating gaps divided by eight

All expectations are for the same nonzero six-spin vector D. The Gram
matrix is computed over the integers on all 64 configurations. The
couplings on the twelve octahedral edges can be arbitrary real numbers.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
open Finset

def U05 (s : Config) := u s 0 5
def U15 (s : Config) := u s 1 5
def U04 (s : Config) := u s 0 4
def ip (a b : Config → ℤ) : ℤ := ∑ s, a s * b s

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem gram :
    ip D D = 12 ∧ ip D U05 = 0 ∧ ip D U15 = 0 ∧ ip D U04 = 0 ∧
    ip U05 U05 = 12 ∧ ip U15 U15 = 12 ∧ ip U04 U04 = 12 ∧
    ip U05 U15 = -6 ∧ ip U05 U04 = -6 ∧ ip U15 U04 = 6 := by
  decide +kernel

noncomputable section

def normSq : ℝ := ∑ s, (D s : ℝ) ^ 2
def mean (J : Weight) : ℝ := (∑ s, (D s : ℝ) * exchange J D s) / normSq
def variance (J : Weight) : ℝ :=
  (∑ s, (exchange J D s - mean J * D s) ^ 2) / normSq

theorem ip_cast (a b : Config → ℤ) :
    (∑ s, (a s : ℝ) * b s) = (ip a b : ℝ) := by
  simp [ip]

theorem normSq_eq : normSq = 12 := by
  simp only [normSq,pow_two,ip_cast,gram.1]
  norm_num

theorem mean_eq (J : Weight) : mean J = energy J := by
  obtain ⟨dd,dx,dy,dz,_⟩ := gram
  have step (s : Config) : (D s : ℝ) * exchange J D s =
      energy J * (D s * (D s : ℝ)) -
        (gap J 0 * ((D s : ℝ) * U05 s) + gap J 1 * ((D s : ℝ) * U15 s) +
          gap J 2 * ((D s : ℝ) * U04 s)) / 2 := by
    rw [residual]
    unfold U05 U15 U04
    ring
  simp only [mean,normSq_eq,step,sum_sub_distrib,← sum_div,sum_add_distrib,
    ← mul_sum,ip_cast,dd,dx,dy,dz]
  push_cast
  ring

theorem variance_eq (J : Weight) : variance J =
    (gap J 0 ^ 2 + gap J 1 ^ 2 + gap J 2 ^ 2 + gap J 3 ^ 2) / 8 := by
  obtain ⟨_,_,_,_,xx,yy,zz,xy,xz,yz⟩ := gram
  have step (s : Config) : (exchange J D s - mean J * D s) ^ 2 =
      (gap J 0 ^ 2 * ((U05 s : ℝ) * U05 s) +
       gap J 1 ^ 2 * ((U15 s : ℝ) * U15 s) +
       gap J 2 ^ 2 * ((U04 s : ℝ) * U04 s) +
       2 * gap J 0 * gap J 1 * ((U05 s : ℝ) * U15 s) +
       2 * gap J 0 * gap J 2 * ((U05 s : ℝ) * U04 s) +
       2 * gap J 1 * gap J 2 * ((U15 s : ℝ) * U04 s)) / 4 := by
    rw [mean_eq,residual]
    unfold U05 U15 U04
    ring
  simp only [variance,normSq_eq,step,← sum_div,sum_add_distrib,
    ← mul_sum,ip_cast,xx,yy,zz,xy,xz,yz,fourth]
  push_cast
  ring

assert_kernel_only gram
assert_kernel_only ip_cast
assert_kernel_only normSq_eq
assert_kernel_only mean_eq
assert_kernel_only variance_eq
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron

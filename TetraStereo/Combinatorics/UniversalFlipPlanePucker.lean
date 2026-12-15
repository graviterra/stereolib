import TetraStereo.Combinatorics.UniversalFlipPlaneBox
import TetraStereo.Combinatorics.UniversalStereo
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.PathConnected

/-!
# A puckered square with opposite signed volumes

Each vertex projects onto a different corner of a square in the first
two coordinates. Opposite edges remain separated, and the supporting
lines of neighboring edges meet only at their common vertex.
The lengths below are in dimensionless units.
-/

namespace TetraStereo.Combinatorics.Universal.FlipPlane

open HexagonStrip UniversalStereo Set
open scoped unitInterval
noncomputable section

def pucker (h c : ℝ) : Pose :=
  ![!₂[h,h,c],!₂[-h,h,-c],!₂[-h,-h,c],!₂[h,-h,-c]]

def start := pucker (3/4) (-3/20)
def finish := pucker (3/4) (3/20)

theorem continuous_volume : Continuous volume := by
  unfold volume det
  fun_prop

theorem continuous_pucker {X : Type} [TopologicalSpace X] {h c : X → ℝ}
    (hh : Continuous h) (hc : Continuous c) :
    Continuous (fun t => pucker (h t) (c t)) := by
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> first | exact hh | exact hc | exact hh.neg | exact hc.neg

theorem dimensions (h c : ℝ) :
    Fits (4*(h^2+c^2)) (4*(h^2+c^2)) (8*h^2) (8*h^2) (8*h^2) (8*h^2) (pucker h c) := by
  simp only [Fits,Icc_self,mem_singleton_iff,normXYZ]
  simp [pucker]
  all_goals
    repeat' apply And.intro
    all_goals ring

theorem pucker_volume (h c : ℝ) : volume (pucker h c) = -16*h^2*c := by
  simp [volume,det,pucker]
  ring

theorem end_dimensions :
    Fits (117/50) (117/50) (9/2) (9/2) (9/2) (9/2) start ∧
    Fits (117/50) (117/50) (9/2) (9/2) (9/2) (9/2) finish := by
  constructor
  · convert dimensions (3/4) (-3/20) using 1 <;> norm_num
  convert dimensions (3/4) (3/20) using 1 <;> norm_num

theorem end_volumes : volume start = 27/20 ∧ volume finish = -27/20 := by
  norm_num [start,finish,pucker_volume]

def Adjacent (P Q R : V) :=
  ∀ s t : ℝ, P + s • (Q-P) = Q + t • (R-Q) → s = 1 ∧ t = 0

structure Embedded (p : Pose) : Prop where
  first : Separated (p 0) (p 1) (p 2) (p 3)
  second : Separated (p 1) (p 2) (p 3) (p 0)
  cornerA : Adjacent (p 3) (p 0) (p 1)
  cornerB : Adjacent (p 0) (p 1) (p 2)
  cornerC : Adjacent (p 1) (p 2) (p 3)
  cornerD : Adjacent (p 2) (p 3) (p 0)

private theorem adjacent_of_axes {P Q R : V} (i j : Fin 3)
    (a : Q i ≠ P i) (b : R i = Q i) (c : P j = Q j) (d : R j ≠ Q j) :
    Adjacent P Q R := by
  intro s t eq
  have u := congrArg (fun z : V => z i) eq
  have v := congrArg (fun z : V => z j) eq
  simp [b] at u
  simp [c] at v
  have e : (s-1)*(Q i-P i) = 0 := by linarith only [u]
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr a)),
    v.resolve_right (sub_ne_zero.mpr d)⟩

theorem pucker_embedded {h : ℝ} (hh : 0 < h) (c : ℝ) : Embedded (pucker h c) := by
  constructor
  · intro s t _ _ e
    have eq := congrArg (fun z : V => z 1) e
    simp [pucker] at eq
    linarith
  · intro s t _ _ e
    have eq := congrArg (fun z : V => z 0) e
    simp [pucker] at eq
    linarith
  · apply adjacent_of_axes 1 0 <;> simp [pucker] <;> linarith
  · apply adjacent_of_axes 0 1 <;> simp [pucker] <;> linarith
  · apply adjacent_of_axes 1 0 <;> simp [pucker] <;> linarith
  apply adjacent_of_axes 0 1 <;> simp [pucker] <;> linarith

assert_kernel_only continuous_volume
assert_kernel_only continuous_pucker
assert_kernel_only dimensions
assert_kernel_only end_dimensions
assert_kernel_only end_volumes
assert_kernel_only pucker_embedded

end
end TetraStereo.Combinatorics.Universal.FlipPlane

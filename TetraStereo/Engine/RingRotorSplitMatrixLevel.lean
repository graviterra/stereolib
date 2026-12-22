import TetraStereo.Engine.RingRotorSplitMatrixMesh

/-! # Exact restart levels and the local two-position kick -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}


variable (S : Model (Fin 2)) (x : Phase (Fin 2)) (q : Record (Fin 2))

def level (n : ℕ) :=
  (S.B n).symm ((S.rewind x q n).1 + S.A n (S.speed n (S.rewind x q n)))

def current (n : ℕ) (v : Plane) := (S.B n).symm v + S.after n v + S.before (n+1) v

def cell (n : ℕ) (v : Plane) := (S.B (n+1)).symm v + S.R (n+1) (S.current n v)

def nearby (n : ℕ) (v z : Plane) :=
  (S.noise (n+1)).symm ((S.B (n+1)).symm (z-v) -
    (S.D (n+1) + S.R (n+1)) (S.current n v))

theorem speed_level (n : ℕ) :
    S.speed (n+1) (S.rewind x q (n+1)) = S.current n (q n) - S.level x q n := by
  simp only [speed,rewind,current,level,undo,map_sub]
  abel

theorem level_step (n : ℕ) :
    S.level x q (n+1) = S.cell n (q n) - S.R (n+1) (S.level x q n) := by
  rw [level,S.speed_level,map_add,map_sub,map_sub,cell,R,rewind]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
  abel

theorem decomposed (n : ℕ) :
    S.invKick (n+1) (S.rewind x q (n+1)) (q (n+1)) =
      S.nearby n (q n) (q (n+1)) + (S.noise (n+1)).symm
        ((S.D (n+1) + S.R (n+1)) (S.level x q n)) := by
  rw [invKick,undo,S.speed_level,rewind,nearby,R]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,map_sub,map_add]
  abel

namespace Planar
variable {S} (H : S.Planar ρ α σ axis)
include H

theorem row_step (L : Plane →L[ℝ] ℝ) (n : ℕ) (v : Plane) :
    H.inverseRow L (n+1) (S.R (n+1) v) = -H.inverseRow L n v := by
  have he : H.inverse (n+1) (S.R (n+1) v) = H.inverse n v := by
    have h := H.cancel_left (n+1) (H.inverse n v)
    rwa [P,ContinuousLinearMap.comp_apply,H.cancel_right] at h
  simp [inverseRow,he,pow_succ]

theorem scalar_level (L : Plane →L[ℝ] ℝ) (n : ℕ) :
    H.inverseRow L n (S.level x q n) = L (S.u x) +
      ∑ j ∈ range n, H.inverseRow L (j+1) (S.cell j (q j)) := by
  induction n with
  | zero =>
    have he : S.level x q 0 = S.P 0 (S.u x) := rfl
    simp [he,inverseRow,H.cancel_left]
  | succ n ih =>
    rw [S.level_step,map_sub,H.row_step,ih,sum_range_succ]
    abel

assert_kernel_only scalar_level
assert_kernel_only decomposed
end Planar
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

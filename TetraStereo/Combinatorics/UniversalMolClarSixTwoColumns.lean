import TetraStereo.Combinatorics.UniversalMolClarSixCoupled

/-! # Five-body failure with only two real columns per ensemble -/
namespace TetraStereo.Clar
open Equiv Six Quantum
open scoped Classical
noncomputable section

namespace Six.Inlay
variable {I J K : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype K]
  (e : Inlay I J K) {D : Quad I} (u v : Perm J)

theorem coupled_low {E : I → I → Prop} (g : D.Legal E) (h : D.Overlap) :
    UpTo 5 (e.coupled D u v) (e.coupled D.swap u v) := by
  apply up_to_iff.mpr
  intro w l
  apply sub_eq_zero.mp
  rw [coupled_read,up_to_iff.mp (e.agree_five g h u v) w l,
    rectangle_five e _ _ _ _ l,rectangle_five e _ _ _ _ l]
  ring

theorem coupled_xz (D : Quad I) {w : Quantum.Word (Sites K)} (r : RealWord w) :
    read (e.coupled D u v) (matrix w) - read (e.coupled D.swap u v) (matrix w) =
      read (e.mixture D u v) (matrix w) - read (e.mixture D.swap u v) (matrix w) := by
  rw [coupled_read,rectangle_xz e _ _ _ _ r,rectangle_xz e _ _ _ _ r,sub_self,mul_zero,add_zero]

assert_kernel_only coupled_low
assert_kernel_only coupled_xz
end Six.Inlay

namespace Patch50.Extension

def shortM := inclusion.coupled core u v
def shortN := inclusion.coupled core.swap u v

theorem short_gap : read shortM (matrix focus) - read shortN (matrix focus) =
    -((2:ℂ)⁻¹)^18 :=
  (inclusion.coupled_xz u v core (extra_real 36)).trans gap

theorem short_different : ¬ Products shortM shortN := by
  intro h
  have d := short_gap
  rw [focus,products_iff.mp h _ (extra_real 36),sub_self] at d
  norm_num at d

theorem short_failure :
    RealColumns shortM ∧ RealColumns shortN ∧
    Support.Drawn G.edge shortM ∧ Support.Drawn G.edge shortN ∧
    energy shortM = 1 ∧ energy shortN = 1 ∧ SameZ shortM shortN ∧
    UpTo 5 shortM shortN ∧ ¬ Products shortM shortN :=
  ⟨inclusion.coupled_real _ _ _,inclusion.coupled_real _ _ _,
    inclusion.coupled_drawn first_ok.1 second_ok.1,
    inclusion.coupled_drawn (D := core.swap) first_ok.1.swap second_ok.1.swap,
    inclusion.coupled_energy first_ok.2 second_ok.2,
    inclusion.coupled_energy (D := core.swap) first_ok.2.swap second_ok.2.swap,
    inclusion.coupled_z first_ok.2 second_ok.2,
    inclusion.coupled_low u v legal overlap,short_different⟩

assert_kernel_only short_gap
assert_kernel_only short_failure
end Patch50.Extension
end
end TetraStereo.Clar

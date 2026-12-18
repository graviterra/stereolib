import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanReflect

/-! # Transport from one hemisphere to the other
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

variable {J : Type*} [Fintype J] {N : ℕ} {L : List J}

theorem hemi_mirrored (N : ℕ) (h : L.Nodup) :
    Mirrored N (hemi N false L) (hemi N true L) := by
  cases L with
  | nil => intro _; rfl
  | cons j L =>
    have c := (box_mirrored N L).cap (box_flat N (List.nodup_cons.mp h).1)
    have d := (shell_mirrored N L).extend j (a := 0) (show N ≤ 2*N by omega)
    rw [show 2*N-N = N by omega,Nat.sub_zero] at d
    intro w
    simp only [hemi,Bool.false_eq_true,if_false,if_true,AddMonoidHom.add_apply,c w,d w]

theorem paired_outer (m : 0 < N) (n : L.Nodup) (u v : Value J)
    (h : ∀ S p, Outer N S p → u S (reflect N S p) = v S p) :
    hemi N false L u = hemi N true L v :=
  (hemi_mirrored N n u).trans (hemi_outer m n true _ _ h)

assert_kernel_only paired_outer
end
end TetraStereo.Clar.Six.Fan

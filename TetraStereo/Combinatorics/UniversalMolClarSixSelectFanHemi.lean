import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanTelescope

/-! # Cubes, shells and the two hemispheres
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

variable {J : Type*} {j : J} {L : List J}

def box (N : ℕ) : List J → Ch J
  | [] => point N
  | i :: L => stripe i 0 (2*N) (box N L)

def shell (N : ℕ) (L : List J) := boundary (box N L)

def hemi (N : ℕ) (b : Bool) : List J → Ch J
  | [] => 0
  | i :: L => endPt i (if b then 2*N else 0) (box N L) +
      stripe i (if b then N else 0) (if b then 2*N else N) (shell N L)

theorem box_flat (N : ℕ) (h : j ∉ L) : Flat (box N L) j N := by
  induction L with
  | nil =>
    intro u v eq
    exact eq ∅ (fun _ => N) ⟨notMem_empty _,rfl⟩
  | cons i L ih =>
    simp only [List.mem_cons,not_or] at h
    exact (ih h.2).stripe _ _ h.1

theorem shell_empty (N : ℕ) : shell N ([] : List J) = 0 := point_cycle N

theorem shell_split (N : ℕ) (h : L.Nodup) :
    shell N L = hemi N true L + hemi N false L := by
  cases L with
  | nil => simp [shell_empty,hemi]
  | cons i L =>
    have no := box_flat N (List.nodup_cons.mp h).1
    rw [shell,box,no.stripe_bd (Nat.zero_le _)]
    simp only [hemi,if_true,Bool.false_eq_true,if_false,shell]
    rw [add_comm (endPt i (2*N) _ + _),add_add_add_comm _ (stripe i 0 N _),
      stripe_join _ _ (Nat.zero_le N) (show N ≤ 2*N by omega)]

theorem equator (N : ℕ) (h : j ∉ L) :
    boundary (hemi N true (j :: L)) = shell N L := by
  have f := box_flat N h
  have s : Flat (shell N L) j N := f.bd
  have z : boundary (shell N L) = 0 := sq_zero _
  simp only [hemi,if_true,boundary_add,f.endPt_bd,s.stripe_bd (show N ≤ 2*N by omega),
    z,stripe_zero,add_zero,s.center]
  change endPt j (2*N) (shell N L) + (shell N L + endPt j (2*N) (shell N L)) = _
  ext w
  simp only [AddMonoidHom.add_apply]
  rw [add_left_comm,twice,add_zero]

theorem singleton (N : ℕ) (j : J) (w : Value J) :
    hemi N true [j] w = w ∅ (Function.update (fun _ => N) j (2*N)) := by
  simp only [hemi,if_true,shell_empty,stripe_zero,add_zero]
  rfl

assert_kernel_only equator
assert_kernel_only shell_split
end
end TetraStereo.Clar.Six.Fan

import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanOuter

/-! # Reflections of intervals, cubes and sphere boundaries
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

open Function
variable {J : Type*} [Fintype J] {j : J} {N : ℕ} {C D : Ch J}

abbrev reflect (N : ℕ) (S : Finset J) (p : Node J) := mirror univ (2*N) S p

def flip (N : ℕ) (w : Value J) : Value J := fun S p => w S (reflect N S p)

def Mirrored (N : ℕ) (C D : Ch J) : Prop := ∀ w, C w = D (flip N w)

theorem Mirrored.cap (h : Mirrored N C D) (t : Flat D j N) :
    Mirrored N (endPt j 0 C) (endPt j (2*N) D) := by
  intro w
  rw [endPt_apply,h,endPt_apply]
  apply t
  intro S p m
  apply congrArg (w S)
  funext i
  by_cases e : i = j
  · subst i; simp [reflect,mirror,m.1]
  simp [reflect,mirror,e]

theorem reflected_stripe (N : ℕ) (S : Finset J) (p : Node J) (j : J) (k : ℕ) :
    update (reflect N S p) j (2*N-1-k) = reflect N (insert j S) (update p j k) := by
  funext i
  by_cases e : i = j
  · subst i; simp [reflect,mirror];omega
  simp [reflect,mirror,e]

theorem Mirrored.extend (h : Mirrored N C D) (j : J) {a b : ℕ} (m : b ≤ 2*N) :
    Mirrored N (stripe j a b C) (stripe j (2*N-b) (2*N-a) D) := by
  intro w
  rw [stripe_apply,h,stripe_apply]
  congr 1
  funext S p
  simp only [flip]
  refine sum_nbij' (fun k => 2*N-1-k) (fun k => 2*N-1-k) ?_ ?_ ?_ ?_ ?_
  · intro k t; simp only [mem_Ico] at *; omega
  · intro k t; simp only [mem_Ico] at *; omega
  · intro k t; simp only [mem_Ico] at *; omega
  · intro k t; simp only [mem_Ico] at *; omega
  intro k t
  have e : 2*N-1-(2*N-1-k) = k := by have := mem_Ico.mp t; omega
  rw [← reflected_stripe,e]

theorem box_mirrored (N : ℕ) (L : List J) : Mirrored N (box N L) (box N L) := by
  induction L with
  | nil =>
    intro w
    apply congrArg (w ∅)
    funext i
    simp [reflect,mirror];omega
  | cons j L ih =>
    simpa [box] using ih.extend j (a := 0) (le_refl _)

theorem shell_mirrored (N : ℕ) (L : List J) : Mirrored N (shell N L) (shell N L) := by
  intro w
  rw [shell,boundary_apply,box_mirrored N L,boundary_apply]
  apply box_grid
  intro S p m
  apply sum_congr rfl
  intro i t
  simp only [flip,reflect,mirror_low m t,mirror_high m t,mem_univ,if_true,add_comm]

assert_kernel_only box_mirrored
assert_kernel_only shell_mirrored
end
end TetraStereo.Clar.Six.Fan

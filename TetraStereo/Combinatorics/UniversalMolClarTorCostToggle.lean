import TetraStereo.Combinatorics.UniversalMolClarTorCostPatch

/-! # Flipping one common dimer

These are permutations of the global physical spin strings.
No auxiliary patch-level spin promise is imposed.
-/
namespace TetraStereo.Clar.TorCost.Locality
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Circle (pStar qStar rStar)
variable {h i n : ℕ}
open Support (flipAt flipEquiv flip_here flip_away flip_twice)
variable {j : Fin h} {a b : J} {x : Torus.State h}

theorem commute (a b : Loc h) (x : Torus.State h) :
    flipAt a (flipAt b x) = flipAt b (flipAt a x) := by
  funext c
  by_cases u : c = a <;> by_cases v : c = b <;> simp only [flipAt,u,v] <;> simp_all

def toggle (j : Fin h) (a : J) : Equiv.Perm (Torus.State h) :=
  (flipEquiv (right j a)).trans (flipEquiv (left j (qStar a)))

theorem toggle_def (j : Fin h) (a : J) (x : Torus.State h) :
    toggle j a x = flipAt (left j (qStar a)) (flipAt (right j a) x) := rfl

theorem toggle_twice (j : Fin h) (a : J) (x : Torus.State h) :
    toggle j a (toggle j a x) = x := by
  rw [toggle_def,toggle_def,commute (right j a),flip_twice,flip_twice]

theorem toggle_commute (j : Fin h) (a b : J) (x : Torus.State h) :
    toggle j a (toggle j b x) = toggle j b (toggle j a x) := by
  simp only [toggle_def]
  rw [commute (right j a) (left j (qStar b)),commute (right j a) (right j b),
    commute (left j (qStar a)) (left j (qStar b)),commute (left j (qStar a)) (right j b)]

theorem toggle_right (j : Fin h) (a : J) (x : Torus.State h) :
    toggle j a x (right j a) = !(x (right j a)) := by simp [toggle_def,right,left]

theorem toggle_left (j : Fin h) (a : J) (x : Torus.State h) :
    toggle j a x (left j (qStar a)) = !(x (left j (qStar a))) := by simp [toggle_def,right,left]

theorem toggle_away_right (n : b ≠ a) : toggle j a x (right j b) = x (right j b) := by
  simp [toggle_def,left,right,n]

theorem toggle_away_left (n : b ≠ qStar a) : toggle j a x (left j b) = x (left j b) := by
  simp [toggle_def,left,right,n]

theorem toggle_preserves {D : Drawing} (u : D a = qStar a) (b : J) :
    bondOK j D b (toggle j a x) ↔ bondOK j D b x := by
  by_cases g : b = a
  · subst b
    rw [bondOK,bondOK,u,toggle_left,toggle_right]
    simp
  · rw [bondOK,bondOK,toggle_away_left (a := a) (b := D b) (by rw [← u];exact D.injective.ne g),toggle_away_right g]

theorem toggle_fixed (j : Fin h) (a : J) (x : Torus.State h) :
    fixed j (toggle j a x) ↔ fixed j x := by
  simp only [fixed,toggle_preserves (D := qStar) (a := a) rfl]

theorem toggle_branch (e : common a) : branchOK j (toggle j a x) ↔ branchOK j x := by
  simp only [branchOK,obeys,toggle_preserves (D := qStar) (a := a) rfl,
    toggle_preserves (D := rStar) (a := a) (Eq.symm e)]

theorem p0 : pStar 0 = 0 := by decide +kernel
theorem q0 : qStar 0 = 1 := by decide +kernel
theorem r0 : rStar 0 = 1 := by decide +kernel
theorem common0 : common 0 := by rw [common,q0,r0]

theorem toggle_mark (j : Fin h) (x : Torus.State h) :
    bondOK j pStar 0 (toggle j 0 x) ↔ ¬bondOK j pStar 0 x := by
  rw [bondOK,bondOK,toggle_right,toggle_away_left (a := 0) (b := pStar 0) (by rw [p0,q0];decide)]
  cases x (left j (pStar 0)) <;> cases x (right j 0) <;> decide

def safe (a : J) := common a ∧ a ≠ 0 ∧ qStar a ≠ 0

theorem mark_fixed (e : safe a) :
    bondOK j pStar 0 (toggle j a x) ↔ bondOK j pStar 0 x := by
  rw [bondOK,bondOK,p0,toggle_away_left (a := a) (b := 0) (Ne.symm e.2.2),toggle_away_right (Ne.symm e.2.1)]

assert_kernel_only toggle_branch
assert_kernel_only toggle_mark
assert_kernel_only mark_fixed
end
end TetraStereo.Clar.TorCost.Locality

import TetraStereo.Combinatorics.UniversalAtlasSolve
import TetraStereo.Combinatorics.UniversalAtlasReplay

/-!
# Partial input through the public solver

Whenever the observations determine a dense input by symmetry and the
zero diagonal alone, the two decisions coincide for every request list.
This removes any pivot hypothesis from the five-site example.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas

theorem solveM_eq_dense {n : ℕ} (o : Fin n) {O : Observations (Fin n)}
    {B : Fin n → Fin n → ℚ} (h : mirror O = allOf B) (cs : List (Constraint (Fin n))) :
    (solveM O cs).out = (denseM o B cs).out := by
  apply Bool.eq_iff_iff.mpr
  rw [solveM_iff,← mirror_iff,h,denseM_iff]
  constructor
  · rintro ⟨T,g,obs⟩
    have eq : T = liftQ B := funext fun i => funext fun j => obs i j _ rfl
    rwa [eq] at g
  exact fun g => ⟨_,g,fun _ _ _ e => congrArg Rat.cast (Option.some.inj e)⟩

namespace Replay
open Fixture

theorem four_mirror (u : ℚ) : mirror (four u) = allOf (D u) := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem solve_iff (u : ℚ) (s t : Sense) :
    (solveM (four u) (cs s t)).out = true ↔ u = if s = t then 3 else 27 := by
  rw [solveM_eq_dense 0 (four_mirror u),dense_iff]

theorem reject : (solveM (four 15) []).out = false :=
  (solveM_eq_dense 0 (four_mirror 15) []).trans impossible

theorem fast (u : ℚ) (requests : List (Constraint Label)) :
    (solveM (four u) requests).steps ≤ fastCost 5 requests.length + 2 := by
  apply solveM_half _ _ (by decide)
  intro i j h
  have lt : i.val < 4 := by omega
  exact .inl (by simp [four,lt])

end Replay

assert_kernel_only solveM_eq_dense
assert_kernel_only Replay.solve_iff
assert_kernel_only Replay.reject
assert_kernel_only Replay.fast
end TetraStereo.Combinatorics.UniversalStereo.Atlas

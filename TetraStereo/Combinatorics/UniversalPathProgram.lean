import TetraStereo.Combinatorics.UniversalPathFork
import TetraStereo.Combinatorics.UniversalPathSolve

/-!
# A total evaluator for arbitrary mixed and branching schedules

Moves are fixed-size templates over an indexed array. The two versions
of the array at a fork differ from their parent in at most two slots.
A depth-first traversal may save and restore these slots on its stack.
The search charges both arms even if the first already accepts. The
program does not require a proof that a submitted schedule succeeds.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path
open Atlas HexagonCage.Runtime

variable {n : ℕ} (cs : List (Constraint (Fin n)))

def evalM : List (Move (Fin n)) → Observations (Fin n) → Meter Bool
  | [],O => Plane.solveM O cs
  | m::ms,O =>
    (unitOp (Move.apply O m)).next fun a =>
      match a.2 with
      | none => evalM ms a.1
      | some T => (evalM ms a.1).or (evalM ms T)

variable (ms : List (Move (Fin n))) (O : Observations (Fin n))

def solveM := (initM O).next fun T => evalM cs ms T

theorem eval_iff : (evalM cs ms O).out = true ↔ Feasible O cs := by
  induction ms generalizing O with
  | nil => exact Plane.solveM_iff _ _
  | cons m ms ih =>
    rw [Move.branch_iff O m cs,evalM]
    simp only [Meter.next,unitOp]
    cases (Move.apply O m).2 with
    | none => simp [ih]
    | some T =>
      simp only [Meter.or,Meter.both,Bool.or_eq_true,ih]
      apply or_congr Iff.rfl
      exact ⟨fun h => ⟨T,rfl,h⟩,fun ⟨_,e,h⟩ => Option.some.inj e ▸ h⟩

theorem solve_iff : (solveM cs ms O).out = true ↔ Feasible O cs :=
  (eval_iff cs ms _).trans (mirror_iff O cs)

theorem solve_five : (solveM cs ms O).out = true ↔
    ∃ D, (∀ i j d, O i j = some d → D i j = (d:ℝ)) ∧ ∃ b, Oriented D cs b 5 :=
  (solve_iff cs ms O).trans (feasible_five O cs)

/-- Includes the complete formula-dependent real fallback at every leaf
where it is needed. A bound expression is not run by the decision. -/
def work : List (Move (Fin n)) → Observations (Fin n) → ℕ
  | [],T => Plane.solveCost T cs
  | m::tail,T =>
    let a := Move.apply T m
    work tail a.1 + (match a.2 with
      | none => 0
      | some U => work tail U + 1) + 2

theorem eval_steps : (evalM cs ms O).steps ≤ work cs ms O := by
  induction ms generalizing O with
  | nil => exact Plane.solveM_steps _ _
  | cons m tail ih =>
    rw [work,evalM]
    simp only [Meter.next,unitOp]
    have l := ih (Move.apply O m).1
    cases (Move.apply O m).2 with
    | none => dsimp only; omega
    | some T =>
      have r := ih T
      dsimp only [Meter.or,Meter.both]
      linarith only [l,r]

theorem solve_steps : (solveM cs ms O).steps ≤
    2*n^2 + 2*n + 2 + work cs ms (mirror O) := by
  have b := eval_steps cs ms (mirror O)
  simp only [solveM,initM,Meter.next,loop]
  rw [show 1 + n*(1+n*(1+1)+1) = 2*n^2+2*n+1 by ring]
  omega

def forks : List (Move (Fin n)) → ℕ
  | [] => 0
  | .fork .. :: tail => forks tail + 1
  | _ :: tail => forks tail

def Leaves (P : Observations (Fin n) → Prop) :
    List (Move (Fin n)) → Observations (Fin n) → Prop
  | [],T => P T
  | m::tail,T =>
    let a := Move.apply T m
    Leaves P tail a.1 ∧ ∀ U, a.2 = some U → Leaves P tail U

private theorem fork_bound (m : Move (Fin n)) (T : Observations (Fin n))
    (h : (Move.apply O m).2 = some T) : forks (m :: ms) = forks ms + 1 := by
  cases m with
  | block => contradiction
  | pin =>
    simp only [Move.apply] at h
    split at h <;> contradiction
  | fork => rfl

private theorem weak_bound (m : Move (Fin n)) :
    2 ^ forks ms ≤ (2:ℕ) ^ forks (m :: ms) := by
  apply Nat.pow_le_pow_right (by decide)
  cases m <;> simp [forks]

theorem work_bound (a : ℕ) (small : Leaves (fun T => Plane.solveCost T cs ≤ a) ms O) :
    work cs ms O ≤ 2 ^ forks ms * (a + 3*ms.length) := by
  induction ms generalizing O with
  | nil => simpa [work,forks] using (show Plane.solveCost O cs ≤ a from small)
  | cons m tail ih =>
    rw [Leaves] at small
    have l := ih _ small.1
    rw [work,List.length_cons]
    have pos : 0 < (2:ℕ)^forks tail := by positivity
    cases e : (Move.apply O m).2 with
    | none =>
      apply le_trans _ (Nat.mul_le_mul_right _ (weak_bound tail m))
      dsimp only
      nlinarith
    | some T =>
      have r := ih _ (small.2 T e)
      rw [fork_bound tail O m T e,pow_succ]
      dsimp only
      nlinarith

theorem solve_dense (hn : 0 < n)
    (dense : Leaves (fun T => ∀ i j, Present T i j) ms (mirror O)) :
    (solveM cs ms O).steps ≤ 2*n^2 + 2*n + 2 +
      2 ^ forks ms * (fastCost n cs.length + 4 + 3*ms.length) := by
  refine (solve_steps cs ms O).trans (Nat.add_le_add_left (work_bound cs ms _ _ ?_) _)
  generalize mirror O = T at *
  induction ms generalizing T with
  | nil =>
    exact (dense_exit T cs hn dense).le
  | cons m tail ih =>
    rw [Leaves] at dense ⊢
    exact ⟨ih _ dense.1,fun U e => ih U (dense.2 U e)⟩

assert_kernel_only eval_iff
assert_kernel_only solve_iff
assert_kernel_only solve_five
assert_kernel_only eval_steps
assert_kernel_only solve_steps
assert_kernel_only work_bound
assert_kernel_only solve_dense
end TetraStereo.Combinatorics.UniversalStereo.Path

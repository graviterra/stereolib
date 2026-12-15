import TetraStereo.Combinatorics.UniversalOrbitFingerprintPolyTriangle
import TetraStereo.Combinatorics.HexagonRuntimeMeter
import Mathlib.Tactic.Ring

/-!
# Sampling schedule and eager arithmetic RAM cost

For each row index s generate t = 0,...,(p-s)(d-1). A row starts
with a fixed-arity length calculation. The meter charges the two
list traversals, construction of each pair and the concatenations.
This cost covers schedule generation alone.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
open HexagonCage.Runtime

def triangle (p d : ℕ) : List (ℕ × ℕ) :=
  (List.range p).flatMap fun s => (List.range ((p-s)*(d-1)+1)).map fun t => (s,t)

theorem mem_triangle (p d s t : ℕ) :
    (s,t) ∈ triangle p d ↔ s < p ∧ t ≤ (p-s)*(d-1) := by
  simp [triangle]

private theorem triangle_double (p d : ℕ) :
    2 * (triangle p d).length = 2*p + (d-1)*p*(p+1) := by
  induction p with
  | zero => simp [triangle]
  | succ p ih =>
    have step : (triangle (p+1) d).length =
        ((p+1)*(d-1)+1) + (triangle p d).length := by
      simp only [triangle,List.length_flatMap,List.length_map,List.length_range]
      rw [List.range_succ_eq_map]
      simp only [List.map_cons,List.map_map,Function.comp_def,Nat.sub_zero,Nat.succ_sub_succ,
        List.sum_cons]
    rw [step,mul_add,ih]
    ring

theorem triangle_length (p d : ℕ) :
    (triangle p d).length = p + (d-1)*p*(p+1)/2 := by
  have h := triangle_double p d
  omega

private def tabM {α : Type} (f : ℕ → α) (k : ℕ) : ℕ → Meter (List α)
  | 0 => unitOp []
  | n+1 => (tabM f (k+1) n).localOp (f k :: ·)

private theorem tabM_out {α : Type} (f : ℕ → α) (k n : ℕ) :
    (tabM f k n).out = (List.range' k n).map f := by
  induction n generalizing k <;> simp_all only [tabM,unitOp,Meter.localOp,List.range',
    List.map_nil,List.map_cons]

private theorem tabM_steps {α : Type} (f : ℕ → α) (k n : ℕ) :
    (tabM f k n).steps = n + 1 := by
  induction n generalizing k <;> simp_all only [tabM,unitOp,Meter.localOp]

private def stripM (p d s : ℕ) : Meter (List (ℕ × ℕ)) :=
  (unitOp ((p-s)*(d-1)+1)).next (tabM (Prod.mk s) 0)

def triangleM (p d : ℕ) : Meter (List (ℕ × ℕ)) :=
  (tabM id 0 p).next fun xs => concatMap xs (stripM p d)

def triangleCost (p d : ℕ) := 2*(p + (d-1)*p*(p+1)/2) + 5*p + 3

@[simp] theorem triangleM_out (p d : ℕ) : (triangleM p d).out = triangle p d := by
  simp only [triangleM,Meter.next,tabM_out,concatMap,List.map_id,stripM,unitOp,
    triangle,List.range_eq_range']

private theorem concat_steps (p d : ℕ) (xs : List ℕ) :
    (concatMap xs (stripM p d)).steps =
      2 * (concatMap xs (stripM p d)).out.length + 4 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [concatMap,cells,List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,
      List.length_append] at ih ⊢
    have row : (stripM p d x).steps = (stripM p d x).out.length + 3 := by
      simp only [stripM,Meter.next,unitOp,tabM_steps,tabM_out,List.length_map,List.length_range']
      omega
    omega

theorem triangleM_steps (p d : ℕ) : (triangleM p d).steps = triangleCost p d := by
  have len := congrArg List.length (triangleM_out p d)
  rw [triangle_length] at len
  simp only [triangleM,Meter.next,tabM_out,List.map_id] at len
  simp only [triangleM,Meter.next,tabM_steps,tabM_out,List.map_id,concat_steps,
    List.length_range',len,triangleCost]
  omega

#guard (triangleM 0 7).out == []
#guard (triangleM 3 1).out == [(0,0),(1,0),(2,0)]
#guard (triangleM 2 2).out == [(0,0),(0,1),(0,2),(1,0),(1,1)]

assert_kernel_only mem_triangle
assert_kernel_only triangle_length
assert_kernel_only triangleM_out
assert_kernel_only triangleM_steps
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint

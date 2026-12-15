import TetraStereo.Combinatorics.UniversalContactCertificate
import TetraStereo.Combinatorics.UniversalContactRepresentatives
import TetraStereo.Combinatorics.UniversalContactDistinct

/-!
# Executable path-component count

The output encodes 2^c by its exponent c. An empty system and an
invalid numeric domain have distinct tags. The scan charges every
comparison of representative labels and all inactive visits.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data
open HexagonCage.Runtime Set Parity

inductive Verdict
  | invalid
  | infeasible
  | power (exponent : ℕ)
  deriving DecidableEq, Repr

variable {J E : Type} [DecidableEq J] (D : Data J E)

def liveM (s : ℚ) (x : J) :=
  (unitOp (4 - D.k x)).localOp fun t => decide (s < t)

def exponent := (distinctM D.xs D.table (D.liveM D.S)).out

def classifyM : Meter Verdict :=
  D.guardM.next fun valid =>
  D.commonM.next fun s =>
  (D.tableM s).next fun z =>
  (distinctM D.xs z.2 (D.liveM s)).next fun c =>
    let good := (unitOp (decide (D.l ≤ s))).localOp (· && z.1)
    (good.localOp fun ok => if ok then Verdict.power c else .infeasible).localOp
      fun answer => if valid then answer else .invalid

theorem classifyM_steps :
    D.classifyM.steps = 5*D.xs.length^2 + 16*D.xs.length +
      D.es.length*(10*D.xs.length+119) + 26 := by
  have n := D.table_length
  change (D.tableM D.commonM.out).out.2.length = D.xs.length at n
  have step (t : Rows J) (s : ℚ) :=
    distinctM_steps D.xs t (D.liveM s) (b := 2) (fun _ => rfl)
  simp only [classifyM,Meter.next,Meter.localOp,unitOp,guardM_steps,commonM_steps,
    tableM_steps,step,n]
  ring

theorem classifyM_out :
    D.classifyM.out = match D.solveM.out with
    | none => .invalid
    | some false => .infeasible
    | some true => .power D.exponent := by
  change (if D.guardM.out then
    (if (decide (D.l ≤ D.S) && (D.tableM D.S).out.1) then Verdict.power D.exponent
    else .infeasible) else .invalid) =
    match (if D.guardM.out then some (decide (D.l ≤ D.S) && (D.fixedM D.S).out)
      else none) with
    | none => .invalid
    | some false => .infeasible
    | some true => .power D.exponent
  rw [D.tableM_ok]
  cases D.guardM.out <;> cases (decide (D.l ≤ D.S) && (D.fixedM D.S).out) <;> rfl

omit [DecidableEq J] in
private theorem visible :
    (fun x => (D.liveM D.S x).out = true) = Live D.S D.K := by
  funext x
  simp only [liveM,Meter.localOp,unitOp,decide_eq_true_eq,Live,K]
  exact propext (by exact_mod_cast (Iff.rfl : D.S < 4-D.k x ↔ D.S < 4-D.k x))

variable {D}

theorem exponent_correct (h : D.Listed) (v : D.Valid) (ok : D.region.Nonempty) :
    Nat.card (ZerothHomotopy D.region) = 2 ^ D.exponent := by
  have eq : (rowsM D.xs D.es D.i D.j (D.edgeM (4-D.S))).out.1 = true := table_pass h v ok
  have count := rowsM_count D.xs D.es D.i D.j (D.edgeM (4-D.S)) h.2 eq (Live D.S D.K)
  rw [components h v ok,exponent,distinctM_out _ _ _ h.2]
  congr 1
  unfold reps
  rw [D.visible]
  exact count.symm

theorem classifyM_correct (h : D.Listed) :
    match D.classifyM.out with
    | .invalid => ¬ D.Valid
    | .infeasible => D.Valid ∧ D.region = ∅
    | .power c => D.Valid ∧ D.region.Nonempty ∧ Nat.card (ZerothHomotopy D.region) = 2 ^ c := by
  rw [D.classifyM_out]
  cases e : D.solveM.out with
  | none => exact (solveM_none h).mp e
  | some b =>
    cases b
    · exact (solveM_false h).mp e
    obtain ⟨v,ok⟩ := (solveM_true h).mp e
    exact ⟨v,ok,exponent_correct h v ok⟩

assert_kernel_only classifyM_steps
assert_kernel_only classifyM_out
assert_kernel_only exponent_correct
assert_kernel_only classifyM_correct
end TetraStereo.Combinatorics.Universal.Flip.Fan.Data

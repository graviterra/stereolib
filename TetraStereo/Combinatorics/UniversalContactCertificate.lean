import TetraStereo.Combinatorics.UniversalContactRows
import TetraStereo.Combinatorics.UniversalContactComponents

/-!
# One compact table for all components

A successful table has one measured base value and one representative
and bit offset for each input tip. Every filling of its free bits gives
a realizable marking. The same table covers the signs of every pose.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data
open HexagonStrip HexagonCage.Runtime Set

variable {J E : Type} [DecidableEq J] (D : Data J E)

def tableM (s : ℚ) :=
  (unitOp (4-s)).next fun u => rowsM D.xs D.es D.i D.j (D.edgeM u)

def table := (D.tableM D.S).out.2

/-- On success return the base and all sign rows, leaving the original
input accessible. A rejection gives no rows. -/
def certificateM : Meter (Option (ℚ × Parity.Rows J)) :=
  D.guardM.next fun valid =>
  D.commonM.next fun s =>
  (D.tableM s).next fun z =>
    let good := ((unitOp (decide (D.l ≤ s))).localOp (valid && ·)).localOp (· && z.1)
    good.localOp fun ok => if ok then some (s,z.2) else none

theorem tableM_steps (s : ℚ) :
    (D.tableM s).steps = 2*D.xs.length+5+D.es.length*(10*D.xs.length+90) := by
  have sum (es : List E) : (es.map (fun _ => (62:ℕ))).sum = es.length * 62 := by
    induction es with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; ring
  simp only [tableM,Meter.next,unitOp,rowsM_steps,edgeM,gateM_steps,
    show 31+31 = (62:ℕ) by decide,sum]
  ring

theorem table_length : D.table.length = D.xs.length := rowsM_length _ _ _ _ _

theorem tableM_ok : (D.tableM D.S).out.1 = (D.fixedM D.S).out := rowsM_flag _ _ _ _ _

theorem certificateM_steps :
    D.certificateM.steps = 7*D.xs.length + D.es.length*(10*D.xs.length+119) + 22 := by
  simp only [certificateM,Meter.next,Meter.localOp,unitOp,guardM_steps,commonM_steps,
    tableM_steps]
  ring

theorem certificateM_out :
    D.certificateM.out = if D.solveM.out = some true then some (D.S,D.table) else none := by
  let valid := D.guardM.out
  let ok := decide (D.l ≤ D.S)
  let z := (D.tableM D.S).out
  change (if ((valid && ok) && z.1) then some (D.S,z.2) else none) =
    if (if valid then some (ok && (D.fixedM D.S).out) else none) = some true
      then some (D.S,z.2) else none
  rw [← D.tableM_ok]
  change _ = if (if valid then some (ok && z.1) else none) = some true
      then some (D.S,z.2) else none
  cases valid <;> cases ok <;> simp

variable {D}

theorem certificateM_iff (h : D.Listed) {s : ℚ} {t : Parity.Rows J} :
    D.certificateM.out = some (s,t) ↔
      (D.Valid ∧ D.region.Nonempty) ∧ (D.S = s ∧ D.table = t) := by
  rw [D.certificateM_out,← solveM_true h]
  split <;> simp_all

theorem table_pass (h : D.Listed) (v : D.Valid) (ok : D.region.Nonempty) :
    (D.tableM D.S).out.1 = true := by
  rw [D.tableM_ok,fixedM_iff h v D.S_top]
  exact ((joint h v).mp ok).2

theorem table_iff (h : D.Listed) (v : D.Valid) (ok : D.region.Nonempty) (b : J → Bool) :
    (∃ g, Parity.paint D.table g = b) ↔ D.accepts b D.S := by
  rw [← flags_iff h v D.S_top]
  have yes := table_pass h v ok
  exact (and_iff_right yes).symm.trans
    (rowsM_solution D.xs D.es D.i D.j (D.edgeM (4-D.S)) h.2 b)

theorem table_complete (h : D.Listed) (v : D.Valid)
    {p : (Fin 3 ⊕ J) → V} (hp : p ∈ D.region) :
    ∃ g, Parity.paint D.table g = signs p :=
  (table_iff h v ⟨p,hp⟩ _).mpr
    (advances (v.peak h) v.pos v.hK D.common_real hp (signs_marked p)).2.1

assert_kernel_only tableM_steps
assert_kernel_only certificateM_steps
assert_kernel_only certificateM_iff
assert_kernel_only table_iff
assert_kernel_only table_complete
end TetraStereo.Combinatorics.Universal.Flip.Fan.Data

import TetraStereo.Combinatorics.UniversalHingeAssembly
import TetraStereo.Combinatorics.UniversalMeterStereo

/-!
# Removing the interior atoms before exact real decision

Emit one ordinary distance constraint per piece. Any further restrictions
on the junctions may share the same coordinate map. The proof uses an
openness hypothesis for these extra restrictions. The decision and the
rational checker are both charged for the complete reduction.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip HexagonCage.Runtime UniversalStereo Work
variable {I : Type}

/-- Every solved interval is open for indirect pieces. The empty case
uses a strict negative upper bound. A loop therefore always fails. -/
def spanBand : Option Window → Band
  | none => .closed 1 (-1)
  | some w => ⟨some (max 0 w.lo),some w.hi,true,true⟩

def request (e : Piece I) : Constraint I := .nonbond e.a e.b (spanBand e.net.solve)

theorem request_iff (e : Piece I) (h : e.net.direct = false) (p : I → V) :
    (request e).Holds p ↔ e.net.Fits ‖p e.a - p e.b‖ := by
  rw [request,Constraint.Holds,← Net.solve_iff]
  cases he : e.net.solve with
  | none =>
    simp [spanBand,Band.contains,Band.closed]
    intro a
    linarith
  | some w =>
    obtain ⟨hl,hu⟩ := Net.solve_open he h
    simp [spanBand,Band.contains,Window.Holds,hl,hu,and_assoc]

def passes (cs : List (Constraint I)) := {p : I → V | ∀ c ∈ cs, c.Holds p}

theorem reduction_iff {E : List (Piece I)} (h : Indirect E) (cs : List (Constraint I)) (p : I → V) :
    Realizes (E.map request ++ cs) p ↔ Function.Injective p ∧ Feasible E p ∧ p ∈ passes cs := by
  simp only [Realizes,List.forall_mem_append,List.forall_mem_map,Feasible,passes,Set.mem_setOf_eq]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun e => forall_congr' fun m => request_iff e (h e m) p

def reduceM (E : List (Piece I)) : Meter (List (Constraint I)) :=
  emit E fun e => e.net.solveM.localOp (fun w => .nonbond e.a e.b (spanBand w))

def size (E : List (Piece I)) := (E.map (fun e => e.net.leaves)).sum

@[simp] theorem reduceM_out (E : List (Piece I)) : (reduceM E).out = E.map request := by
  simp [reduceM,emit,Meter.localOp,Net.solveM_out,request]

theorem reduceM_steps (E : List (Piece I)) : (reduceM E).steps = 1 + 4 * size E := by
  simp only [reduceM,emit,cells,Meter.localOp,Nat.add_assoc,show 1+1=2 from rfl,
    Net.solveM_steps,size]
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    omega

variable [DecidableEq I] (atoms : List I) (E : List (Piece I)) (cs : List (Constraint I))

/-- Appending the emitted list incurs a further visit to each request.
These definitions charge that traversal explicitly. -/
def prepareM := append (reduceM E) (unitOp cs)
def decideM := (prepareM E cs).next (stereoSolveM atoms)
def witnessM (q : UniversalStereo.Coord I → ℚ) := (prepareM E cs).next fun ds => stereoCheckM atoms ds q

omit [DecidableEq I] in
@[simp] theorem prepareM_out : (prepareM E cs).out = E.map request ++ cs := by
  simp only [prepareM,append,unitOp,reduceM_out]

omit [DecidableEq I] in
theorem prepareM_steps : (prepareM E cs).steps = 4 * size E + E.length + 3 := by
  simp only [prepareM,append,unitOp,reduceM_steps,reduceM_out,List.length_map]
  omega

theorem decideM_steps : (decideM atoms E cs).steps =
    4 * size E + E.length + 4 + (stereoSolveM atoms (E.map request ++ cs)).steps := by
  simp only [decideM,Meter.next,prepareM_out,prepareM_steps]
  omega

theorem witnessM_steps (q : UniversalStereo.Coord I → ℚ) : (witnessM atoms E cs q).steps =
    4 * size E + E.length + 4 + (stereoCheckM atoms (E.map request ++ cs) q).steps := by
  simp only [witnessM,Meter.next,prepareM_out,prepareM_steps]
  omega

theorem witnessM_iff (full : ∀ i, i ∈ atoms) (h : Indirect E) (q : UniversalStereo.Coord I → ℚ) :
    (witnessM atoms E cs q).out = true ↔
      let p := decode (fun i => (q i : ℝ))
      Function.Injective p ∧ Feasible E p ∧ p ∈ passes cs := by
  rw [witnessM,Meter.next,prepareM_out]
  exact (stereoCheckM_spec atoms _ q full).1.trans (reduction_iff h cs _)

variable [Fintype I]

theorem decideM_iff (full : ∀ i, i ∈ atoms) (h : Indirect E) (o : IsOpen (passes cs)) :
    (decideM atoms E cs).out = true ↔ ∃ p ∈ passes cs, Built E p := by
  simp only [decideM,Meter.next,prepareM_out,(stereoSolveM_spec atoms _ full).1,reduction_iff h]
  constructor
  · rintro ⟨p,_,f,m⟩
    exact (assembly_open h o).mp ⟨p,m,f⟩
  rintro ⟨p,m,b⟩
  exact ⟨p,b.2.1,b.feasible,m⟩

theorem decideM_spatial (full : ∀ i, i ∈ atoms) (h : Indirect E) :
    (decideM atoms E []).out = true ↔ ∃ p, Built E p := by
  simpa [passes] using decideM_iff atoms E [] full h (by simp [passes])

assert_kernel_only request_iff
assert_kernel_only reduction_iff
assert_kernel_only reduceM_steps
assert_kernel_only decideM_steps
assert_kernel_only witnessM_steps
assert_kernel_only witnessM_iff
assert_kernel_only decideM_iff
assert_kernel_only decideM_spatial
end TetraStereo.Combinatorics.Universal.Hinge

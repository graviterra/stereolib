import TetraStereo.Combinatorics.HexagonRuntimeDiscovery
import TetraStereo.Combinatorics.HexagonRuntimeSolve

/-!
# The run-time bound from adjacency input

Input sizes are the vertex cardinality n, the length m of the supplied
vertex list, and h requested signs. A list may repeat labels. Each bound
is a fixed sum of products in these parameters except for the explicit
factor 2^f in the bare case. Here f counts free occurrences of rings on
the actual traversal. The proof also covers failure of the cover search.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime
variable {I : Type} [Fintype I] [DecidableEq I] (G : I → I → Prop) [DecidableRel G]
  (atoms : List I) (hands : List (Hand I))

def runM (saturated : Bool) : Meter (Option Bool) :=
  (findM G atoms).next fun
  | none => (girthM G).localOp fun b => if b then none else some false
  | some t => (if saturated then solveCapM G t hands else solveM G t hands).localOp some

def freeCount := match findCover G atoms with
  | some t => free G t.rings
  | none => 0

def setupCost (n m : ℕ) := discovery n m + girthCost n + 2
def capCost (n h : ℕ) := capWork n h (n+2)
def overhead (n h : ℕ) := bareWork n h (n+2) 0
def perWord (n h : ℕ) := 5*(n+2) + checkCost n h (n+2) + 1

theorem runM_out (saturated : Bool) :
    (runM G atoms hands saturated).out = run G atoms hands saturated := by
  simp only [runM,Meter.next,findM_out,run]
  cases findCover G atoms with
  | none => simp only [Meter.localOp,girthM_out,decide_eq_true_eq]
  | some t => cases saturated <;>
      simp only [Meter.localOp,solveM_out,solveCapM_out,Bool.false_eq_true,if_false,if_true]

theorem rings_bound {t : Plan I} (e : findCover G atoms = some t) :
    t.rings.length ≤ Fintype.card I + 2 := by
  simp only [Plan.rings,List.length_cons,List.length_map,Plan.links]
  exact Nat.succ_le_succ (Nat.succ_le_succ (findCover_length e))

theorem runM_bound (saturated : Bool) :
    let n := Fintype.card I
    let h := hands.length
    (runM G atoms hands saturated).steps ≤ setupCost n atoms.length +
      (if saturated then capCost n h else overhead n h + 2^(freeCount G atoms)*perWord n h) := by
  have hd := findM_bound G atoms
  simp only [runM,Meter.next,findM_out,setupCost,freeCount]
  cases e : findCover G atoms with
  | none =>
    simp only [Meter.localOp,girthM_steps]
    omega
  | some t =>
    have h := rings_bound G atoms e
    cases saturated
    · have hc := (solveM_bound G t hands).trans (bareWork_mono h)
      rw [bareWork_affine] at hc
      simp only [Meter.localOp,Bool.false_eq_true,if_false,overhead,perWord]
      omega
    · have hc := (solveCapM_steps G t hands).le.trans (capWork_mono h)
      simp only [Meter.localOp,if_true,capCost]
      omega

theorem runM_bare :
    let n := Fintype.card I
    let h := hands.length
    (runM G atoms hands false).steps ≤ setupCost n atoms.length + overhead n h +
      2^(freeCount G atoms) * perWord n h := by
  simp only [add_assoc]
  exact runM_bound G atoms hands false

theorem runM_capped :
    let n := Fintype.card I
    (runM G atoms hands true).steps ≤ setupCost n atoms.length + capCost n hands.length :=
  runM_bound G atoms hands true

assert_kernel_only runM_out
assert_kernel_only runM_bound
assert_kernel_only runM_bare
assert_kernel_only runM_capped

end TetraStereo.Combinatorics.HexagonCage.Runtime

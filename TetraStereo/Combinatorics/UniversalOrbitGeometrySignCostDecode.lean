import TetraStereo.Combinatorics.UniversalOrbitGeometrySignCostMatrix

/-!
# Reading the mask and total finite matrix work

Build the literal list once, sharing it between the pivots, the scan
for a conflict and the decoder. The eager decoder visits every column
even if two reachability rows first differ early.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph.Arithmetic
open HexagonCage.Runtime UniversalStereo.Gauge
variable {n : ℕ}

def peakM (T : Board n) : List (Lit (Fin n)) → Meter ℕ
  | [] => unitOp 0
  | u::us => (unitOp (conflict ops (atCell T) u)).both (peakM T us) ops.hi

theorem peakM_out (T : Board n) (ls : List (Lit (Fin n))) :
    (peakM T ls).out = critical ops (atCell T) ls := by
  unfold critical
  induction ls with
  | nil => rfl
  | cons u us ih => simp only [peakM,unitOp,Meter.both,ih,peak]

theorem peakM_steps (T : Board n) (ls : List (Lit (Fin n))) :
    (peakM T ls).steps = loop ls.length 1 := by
  induction ls with
  | nil => simp [peakM,unitOp,loop]
  | cons u us ih =>
    simp only [peakM,Meter.both,unitOp,ih,List.length_cons,loop]
    ring

def scanM (a b : Lit (Fin n) → Bool) : List (Lit (Fin n)) → Meter Bool
  | [] => unitOp false
  | u::us => (unitOp (a u,b u)).both (scanM a b us)
      (fun p tail => if p.1 = p.2 then tail else p.2)

theorem scanM_out (a b : Lit (Fin n) → Bool) (ls : List (Lit (Fin n))) :
    (scanM a b ls).out = (rowMeter a b ls).1 := by
  induction ls with
  | nil => rfl
  | cons u us ih =>
    simp only [scanM,unitOp,Meter.both,ih,rowMeter]
    split <;> rfl

theorem scanM_steps (a b : Lit (Fin n) → Bool) (ls : List (Lit (Fin n))) :
    (scanM a b ls).steps = loop ls.length 1 := by
  induction ls with
  | nil => simp [scanM,unitOp,loop]
  | cons u us ih =>
    simp only [scanM,Meter.both,unitOp,ih,List.length_cons,loop]
    ring

def decodeM (ls : List (Lit (Fin n))) (T : Board n) :=
  (peakM T ls).next fun t =>
    let R := UniversalStereo.Gauge.reachable ops (atCell T) t
    (vectorM n fun i => scanM (R (i,true)) (R (i,false)) ls).localOp (Prod.mk t)

def decodeCost (n : ℕ) := loop (2*n) 1 + (tabCost n (loop (2*n) 1) + 1) + 1

theorem decodeM_out (ls : List (Lit (Fin n))) (T : Board n) :
    (decodeM ls T).out = let b := best ops (atCell T) ls; (b.1,Vector.ofFn b.2) := by
  simp only [decodeM,Meter.next,Meter.localOp,vectorM_out,scanM_out,peakM_out]
  rfl

theorem decodeM_steps (T : Board n) :
    (decodeM (literals n) T).steps = decodeCost n := by
  simp only [decodeM,Meter.next,Meter.localOp,peakM_steps,count_literals,decodeCost]
  rw [vectorM_steps _ _ (fun _ => by rw [scanM_steps,count_literals])]

def literalsM (n : ℕ) := (⟨literals n,loop (2*n) 1⟩ : Meter (List (Lit (Fin n))))

def matrixM (rs : List (Sample n)) :=
  (literalsM n).next fun ls => (computeM rs ls).next (decodeM ls)

def matrixCost (n k : ℕ) := loop (2*n) 1 + (computeCost n k + decodeCost n + 1) + 1

theorem matrixM_out (rs : List (Sample n)) :
    (matrixM rs).out = UniversalStereo.Gauge.solve ops rs := by
  simp only [matrixM,literalsM,Meter.next,computeM_out,decodeM_out]
  rfl

theorem matrixM_steps (rs : List (Sample n)) :
    (matrixM rs).steps = matrixCost n rs.length := by
  simp only [matrixM,literalsM,Meter.next,computeM_steps,decodeM_steps,matrixCost]

theorem matrixCost_eq (n : ℕ) : matrixCost n (n^2) = 96*n^3 + 78*n^2 + 28*n + 16 := by
  unfold matrixCost decodeCost computeCost loadCost recordCost boardCost tabCost loop
  ring

assert_kernel_only peakM_out
assert_kernel_only peakM_steps
assert_kernel_only scanM_out
assert_kernel_only scanM_steps
assert_kernel_only decodeM_out
assert_kernel_only decodeM_steps
assert_kernel_only matrixM_out
assert_kernel_only matrixM_steps
assert_kernel_only matrixCost_eq

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph.Arithmetic

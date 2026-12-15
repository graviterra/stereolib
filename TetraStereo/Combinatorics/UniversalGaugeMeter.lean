import TetraStereo.Combinatorics.UniversalGaugeMatrix

/-!
# Comparison cost of the materialized solver

Charge one comparison for each call to hi or lo and one for each
reachability lookup in the decoder. A reflexive lookup gets the same
charge even if equality short-circuits the comparison. These charges
bound calls to the scalar order on W. They exclude constructing a
reading's four weights, structural operations on lists and arrays,
index arithmetic, and the bit cost of an individual comparison.

The instrumented loops accumulate charges while computing their
outputs. In particular a pivot tabulates the values together with
their charges before collecting either projection. The decoder stops
each row comparison at the first different column.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge

variable {A B W : Type} {n : ℕ}

namespace Work

def hi (o : Ops W) (a b : W) : W × ℕ := (o.hi a b,1)
def lo (o : Ops W) (a b : W) : W × ℕ := (o.lo a b,1)

/-- Left fold carrying the comparison total as a second accumulator. -/
def run (step : A → B → A × ℕ) (s : A × ℕ) : List B → A × ℕ
  | [] => s
  | x::xs =>
    let t := step s.1 x
    run step (t.1,s.2+t.2) xs

theorem run_eq (step : A → B → A × ℕ) (f : A → B → A) (c : ℕ)
    (eq : ∀ a b, step a b = (f a b,c)) (s : A × ℕ) (xs : List B) :
    run step s xs = (xs.foldl f s.1,s.2 + xs.length*c) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [run,eq,ih,List.foldl_cons,List.length_cons,Nat.add_mul,one_mul]
    congr 1
    omega

def tabulate (f : Fin n → A × ℕ) : Vector A n × ℕ :=
  let t := Vector.ofFn f
  (t.map Prod.fst,((List.finRange n).map fun i => t[i.val].2).sum)

theorem tabulate_out (f : Fin n → A × ℕ) :
    (tabulate f).1 = Vector.ofFn (fun i => (f i).1) := by
  apply Vector.ext
  intro i h
  simp [tabulate]

theorem tabulate_charge (f : Fin n → A × ℕ) :
    (tabulate f).2 = ((List.finRange n).map fun i => (f i).2).sum := by
  simp [tabulate]

private theorem sum_const (c : ℕ) (xs : List A) :
    (xs.map fun _ => c).sum = xs.length*c := by
  induction xs with
  | nil => simp
  | cons _ _ _ => simp [Nat.add_mul,Nat.add_comm]

theorem tabulate_eq (f : Fin n → A × ℕ) (g : Fin n → A) (c : ℕ)
    (eq : ∀ i, f i = (g i,c)) : tabulate f = (Vector.ofFn g,n*c) := by
  apply Prod.ext
  · simp only [tabulate_out,eq]
  simp only [tabulate_charge,eq,sum_const,List.length_finRange]

theorem tabulate_bound (f : Fin n → A × ℕ) (c : ℕ) (le : ∀ i, (f i).2 ≤ c) :
    (tabulate f).2 ≤ n*c := by
  have go (xs : List (Fin n)) : (xs.map fun i => (f i).2).sum ≤ xs.length*c := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul,add_comm _ c]
      exact Nat.add_le_add (le _) ih
  rw [tabulate_charge]
  simpa only [List.length_finRange] using go (List.finRange n)

def markM (o : Ops W) (T : Table n W) (u v : Lit (Fin n)) (w : W) : Table n W × ℕ :=
  let i := slot u
  let j := slot v
  let row := T[i.val]
  let d := hi o row[j.val] w
  (T.set i.val (row.set j.val d.1),d.2)

def recordM (o : Ops W) (T : Table n W) (k : Ban (Fin n) W) : Table n W × ℕ :=
  let a := markM o T k.u (opp k.v) k.w
  let b := markM o a.1 k.v (opp k.u) k.w
  (b.1,a.2+b.2)

def loadM (o : Ops W) (rs : List (Reading (Fin n) W)) :=
  run (recordM o) (material (fun _ _ => o.zero),0) (rs.flatMap Reading.bans)

theorem load_eq (o : Ops W) (rs : List (Reading (Fin n) W)) :
    loadM o rs = (loadTable o (rs.flatMap Reading.bans),8*rs.length) := by
  have count : (rs.flatMap Reading.bans).length = 4*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
        show r.bans.length = 4 from rfl]
      omega
  rw [loadM,run_eq (recordM (n := n) o) (record o) 2 (fun _ _ => rfl),count]
  exact Prod.ext rfl (by dsimp; omega)

def pivotM (o : Ops W) (D : Grid A W) (k i j : A) : W × ℕ :=
  let link := lo o (D i k) (D k j)
  let result := hi o (D i j) link.1
  (result.1,link.2+result.2)

def sweepM (o : Ops W) (T : Table n W) (k : Lit (Fin n)) : Table n W × ℕ :=
  tabulate fun i => tabulate fun j => pivotM o (atCell T) k (literal i) (literal j)

theorem sweep_eq (o : Ops W) (T : Table n W) (k : Lit (Fin n)) :
    sweepM o T k = (sweep o T k,(2*n)*((2*n)*2)) := by
  unfold sweepM sweep material
  apply tabulate_eq
  intro i
  apply tabulate_eq
  intro j
  rfl

def computeM (o : Ops W) (rs : List (Reading (Fin n) W)) :=
  run (sweepM o) (loadM o rs) (literals n)

theorem compute_eq (o : Ops W) (rs : List (Reading (Fin n) W)) :
    computeM o rs = (compute o rs,8*rs.length + 2*(2*n)^3) := by
  rw [computeM,run_eq _ (sweep o) _ (sweep_eq o),load_eq,count_literals]
  exact Prod.ext rfl (by dsimp; ring)

/-- Each literal contributes one low comparison for the mutual
obstruction and one high comparison against the remaining peak. -/
def criticalM (o : Ops W) (Z : Grid (Lit A) W) : List (Lit A) → W × ℕ
  | [] => (o.zero,0)
  | u::us =>
    let localCost := lo o (Z u (opp u)) (Z (opp u) u)
    let rest := criticalM o Z us
    let result := hi o localCost.1 rest.1
    (result.1,localCost.2+rest.2+result.2)

theorem critical_eq (o : Ops W) (Z : Grid (Lit A) W) (ls : List (Lit A)) :
    criticalM o Z ls = (critical o Z ls,2*ls.length) := by
  induction ls with
  | nil => rfl
  | cons u us ih =>
    rw [criticalM,ih,List.length_cons]
    exact Prod.ext rfl (by dsimp [hi,lo]; omega)

def maskM (R : Lit (Fin n) → Lit (Fin n) → Bool) :=
  tabulate (decodeMeter R (literals n))

theorem mask_eq (R : Lit (Fin n) → Lit (Fin n) → Bool) :
    (maskM R).1 = Vector.ofFn (decode R (literals n)) :=
  tabulate_out _

theorem mask_bound (R : Lit (Fin n) → Lit (Fin n) → Bool) :
    (maskM R).2 ≤ 2*n*(2*n) := by
  have bound := tabulate_bound _ _ (decodeMeter_bound R (literals n))
  rw [count_literals] at bound
  exact bound.trans_eq (by ring)

end Work

def solveMeter (o : Ops W) (rs : List (Reading (Fin n) W)) : (W × Vector Bool n) × ℕ :=
  let closed := Work.computeM o rs
  let z := atCell closed.1
  let cost := Work.criticalM o z (literals n)
  let mask := Work.maskM (reachable o z cost.1)
  ((cost.1,mask.1),closed.2+cost.2+mask.2)

theorem solveMeter_eq (o : Ops W) (rs : List (Reading (Fin n) W)) :
    (solveMeter o rs).1 = solve o rs := by
  simp only [solveMeter,Work.compute_eq,Work.critical_eq,Work.mask_eq]
  rfl

theorem solveMeter_bound (o : Ops W) (rs : List (Reading (Fin n) W)) :
    (solveMeter o rs).2 ≤ 8*rs.length + 2*(2*n)^3 + 2*(2*n) + 2*n*(2*n) := by
  simp only [solveMeter,Work.compute_eq,Work.critical_eq,count_literals]
  exact Nat.add_le_add_left (Work.mask_bound _) _

theorem solveMeter_spec (o : Ops W) (rs : List (Reading (Fin n) W)) :
    ((solveMeter o rs).1.1,bits (solveMeter o rs).1.2) =
      best o (prepare o rs (literals n)) (literals n) := by
  rw [solveMeter_eq,solve_eq]

assert_kernel_only Work.tabulate_eq
assert_kernel_only Work.tabulate_bound
assert_kernel_only Work.load_eq
assert_kernel_only Work.sweep_eq
assert_kernel_only Work.compute_eq
assert_kernel_only Work.critical_eq
assert_kernel_only Work.mask_eq
assert_kernel_only Work.mask_bound
assert_kernel_only solveMeter_eq
assert_kernel_only solveMeter_bound
assert_kernel_only solveMeter_spec
end TetraStereo.Combinatorics.UniversalStereo.Gauge

import TetraStereo.Combinatorics.UniversalCellGraphMeterEdge

/-!
# Measured construction of the finite connectivity formula

All formulas are stored by reference. After computing the endpoint
vectors and the adjacency matrix, the additional arithmetic RAM work
is exactly 4 k³ + 5 k² + 7 k + 10 for a list of k labels. This covers
construction of the shared formula. A traversal that revisits shared
subformulas must separately pay for each such occurrence.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open HexagonCage.Runtime Work

variable {α β γ : Type}

namespace Cover

def countM : List α → Meter ℕ
  | [] => unitOp 0
  | _ :: xs => (countM xs).localOp Nat.succ

@[simp] theorem countM_out (xs : List α) : (countM xs).out = xs.length := by
  induction xs <;> simp_all only [countM,Meter.localOp,unitOp,List.length_nil,List.length_cons]

theorem countM_steps (xs : List α) : (countM xs).steps = xs.length+1 := by
  induction xs <;> simp_all only [countM,Meter.localOp,unitOp,List.length_nil,List.length_cons]

def zipM (f : α → β → Meter γ) : List α → List β → Meter (List γ)
  | a::as,b::bs => (f a b).both (zipM f as bs) List.cons
  | _,_ => unitOp []

@[simp] theorem zipM_out (f : α → β → Meter γ) (as : List α) (bs : List β) :
    (zipM f as bs).out = List.zipWith (fun a b => (f a b).out) as bs := by
  induction as generalizing bs <;> cases bs <;>
    simp_all only [zipM,unitOp,Meter.both,List.zipWith]

theorem zipM_steps (f : α → β → Meter γ) (as : List α) (bs : List β)
    (len : as.length = bs.length) (k : ℕ) (fee : ∀ a ∈ as, ∀ b ∈ bs, (f a b).steps = k) :
    (zipM f as bs).steps = loop as.length k := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [zipM,unitOp,loop]
  | cons a as ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have recFee (p) (hp : p ∈ as) (q) (hq : q ∈ bs) :=
        fee p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
      have h := ih bs (by simpa using len) recFee
      simp only [zipM,Meter.both,fee a (by simp) b (by simp),h,List.length_cons,
        loop,Nat.succ_mul]
      omega

variable (p q : List (Formula β))

def dotM := (zipM (fun f g => unitOp (f.and g)) p q).next (Work.foldM .bot Formula.or unitOp)

def dotCost (k : ℕ) := loop k 1 + loop k 1 + 1

@[simp] theorem dotM_out : (dotM p q).out = dot p q := by
  simp only [dotM,Meter.next,zipM_out,unitOp,Work.foldM_out,dot,Formula.any,id]

theorem dotM_steps (h : p.length = q.length) : (dotM p q).steps = dotCost p.length := by
  have hz := zipM_steps (fun (a b : Formula β) => unitOp (a.and b)) p q h 1
    (fun _ _ _ _ => rfl)
  simp only [dotM,Meter.next,hz,zipM_out,Work.foldM_steps]
  simp only [unitOp,cells_const,List.length_zipWith,← h,min_self,dotCost]

variable (rows : List (List (Formula β)))

def propagateM : ℕ → Meter (List (Formula β))
  | 0 => unitOp p
  | n+1 => (propagateM n).next fun prev =>
    zipM (fun f row => (dotM prev row).localOp f.or) p rows

def propagateCost (k n : ℕ) := 1 + n * (loop k (dotCost k + 1) + 1)

@[simp] theorem propagateM_out (n : ℕ) :
    (propagateM p rows n).out = propagate p rows n := by
  induction n <;> simp_all only [propagateM,Meter.next,zipM_out,Meter.localOp,unitOp,
    dotM_out,propagate]

theorem propagate_length (n : ℕ) (h : p.length = rows.length) :
    (propagate p rows n).length = p.length := by
  cases n <;> simp only [propagate,List.length_zipWith,← h,min_self]

theorem propagateM_steps (n : ℕ) (h : p.length = rows.length)
    (square : ∀ row ∈ rows, row.length = p.length) :
    (propagateM p rows n).steps = propagateCost p.length n := by
  induction n with
  | zero => simp [propagateM,propagateCost,unitOp]
  | succ n ih =>
    have fee (f : Formula β) (row) (hr : row ∈ rows) :
        ((dotM (propagate p rows n) row).localOp f.or).steps = dotCost p.length + 1 := by
      have he := propagate_length p rows n h
      simp only [Meter.localOp,dotM_steps _ _ (he.trans (square row hr).symm),he]
    rw [propagateM,Meter.next]
    simp only [ih,propagateM_out]
    rw [zipM_steps _ p rows h (dotCost p.length + 1) (fun f _ row hr => fee f row hr)]
    unfold propagateCost
    ring

assert_kernel_only dotM_out
assert_kernel_only dotM_steps
assert_kernel_only propagateM_out
assert_kernel_only propagateM_steps

end Cover

open Cover

variable [DecidableEq α] [DecidableEq β] (xs : List α) (cs : List (Formula (α ⊕ β)))
  (x y : α → Expr β) (r : β)

def connectM :=
  let table := ((emit cs (endpointFM x r)).both (matrixM xs r cs) Prod.mk).both
    (countM cs) Prod.mk
  let reached := table.next fun z => propagateM z.1.1 z.1.2 z.2
  (reached.both (emit cs (endpointFM y r)) Prod.mk).next fun z => dotM z.1 z.2

def connectCost :=
  let k := cs.length
  cells cs (endpointCost x) + cells cs (endpointCost y) + matrixCost xs r cs +
    (4*k^3 + 5*k^2 + 7*k + 10)

@[simp] theorem connectM_out : (connectM xs cs x y r).out = connect xs cs x y r := by
  simp only [connectM,Meter.next,Meter.both,emit,endpointFM_out,matrixM_out,countM_out,
    propagateM_out,dotM_out,connect]

theorem connectM_steps : (connectM xs cs x y r).steps = connectCost xs cs x y r := by
  let p := cs.map (endpointF x r)
  let rows := cs.map fun c => cs.map fun d => edgeF xs r d c
  have h : p.length = rows.length := by simp [p,rows]
  have square : ∀ row ∈ rows, row.length = p.length := by simp [p,rows]
  have h' : (propagate p rows cs.length).length = (cs.map (endpointF y r)).length :=
    (propagate_length _ _ _ h).trans (by simp [p])
  simp only [connectM,Meter.next,Meter.both,emit,endpointFM_out,endpointFM_steps,
    matrixM_out,matrixM_steps,countM_out,countM_steps,propagateM_out]
  rw [propagateM_steps p rows cs.length h square,dotM_steps _ _ h',propagate_length _ _ _ h]
  simp only [p,List.length_map,propagateCost,dotCost,loop,connectCost]
  ring

assert_kernel_only connectM_out
assert_kernel_only connectM_steps

end TetraStereo.Combinatorics.Universal.Cell

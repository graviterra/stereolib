import TetraStereo.Combinatorics.UniversalCellGraphMeter

/-!
# Boolean propagation without expanding any reachability formula

The inner product fuses the two lists into a single right fold.
Its work counts one conjunction and one disjunction per entry, plus
the empty test. Both operations consume actual truth values.
-/

namespace TetraStereo.Combinatorics.Universal.Cell.Cover

open HexagonCage.Runtime

variable {β : Type}

def boolDotM : List Bool → List Bool → Meter Bool
  | a::as,b::bs => (unitOp (a && b)).or (boolDotM as bs)
  | _,_ => unitOp false

theorem boolDotM_steps (p q : List Bool) (h : p.length = q.length) :
    (boolDotM p q).steps = loop p.length 1 := by
  induction p generalizing q with
  | nil => cases q <;> simp [boolDotM,unitOp,loop]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [boolDotM,unitOp,Meter.or,Meter.both,ih q (by simpa using h),
        loop,List.length_cons,Nat.succ_mul]
      omega

def boolReachM (p : List Bool) (rows : List (List Bool)) : ℕ → Meter (List Bool)
  | 0 => unitOp p
  | n+1 => (boolReachM p rows n).next fun prev =>
    zipM (fun seed row => (boolDotM prev row).localOp (seed || ·)) p rows

theorem boolReachM_length (p : List Bool) (rows : List (List Bool)) (n : ℕ)
    (h : p.length = rows.length) :
    (boolReachM p rows n).out.length = p.length := by
  cases n <;> simp only [boolReachM,Meter.next,unitOp,zipM_out,List.length_zipWith,← h,min_self]

theorem boolReachM_steps (p : List Bool) (rows : List (List Bool)) (n : ℕ)
    (h : p.length = rows.length) (square : ∀ row ∈ rows, row.length = p.length) :
    (boolReachM p rows n).steps = 1 + n * (loop p.length (loop p.length 1 + 1) + 1) := by
  induction n with
  | zero => simp [boolReachM,unitOp]
  | succ n ih =>
    have fee (a : Bool) (row) (hr : row ∈ rows) :
        ((boolDotM (boolReachM p rows n).out row).localOp (a || ·)).steps =
        loop p.length 1 + 1 := by
      have he := boolReachM_length p rows n h
      simp only [Meter.localOp,boolDotM_steps _ _ (he.trans (square row hr).symm),he]
    rw [boolReachM,Meter.next]
    simp only [ih]
    rw [zipM_steps _ p rows h (loop p.length 1 + 1) (fun a _ row hr => fee a row hr)]
    ring

variable (b : β → ℚ)

theorem boolDotM_check (p q : List (Formula β)) :
    (boolDotM (p.map (Formula.check b)) (q.map (Formula.check b))).out =
      (dot p q).check b := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons d q =>
      simp only [List.map_cons,boolDotM,Meter.or,Meter.both,unitOp,ih]
      rfl

theorem boolReachM_check (p : List (Formula β)) (rows : List (List (Formula β))) (n : ℕ) :
    (boolReachM (p.map (Formula.check b)) (rows.map (List.map (Formula.check b))) n).out =
      (propagate p rows n).map (Formula.check b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [boolReachM,Meter.next,zipM_out,Meter.localOp,ih,propagate,
      List.zipWith_map,List.map_zipWith,boolDotM_check,Formula.check]

assert_kernel_only boolDotM_check
assert_kernel_only boolDotM_steps
assert_kernel_only boolReachM_check
assert_kernel_only boolReachM_steps

end TetraStereo.Combinatorics.Universal.Cell.Cover

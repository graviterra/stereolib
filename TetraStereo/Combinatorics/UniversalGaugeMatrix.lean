import TetraStereo.Combinatorics.UniversalGaugeReadings

/-! # Materialized matrix implementation

Each pivot tabulates a fresh square matrix. No call to the cubic solver
recursively evaluates an expression for the earlier pivots. A slot
identifies one of the two literals for each of n sites.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge
open Relation
variable {I A W : Type}

variable {n : ℕ}

def literals (n : ℕ) := (List.finRange (2*n)).map fun j =>
  ((⟨j.val/2, by omega⟩ : Fin n), decide (j.val%2 = 1))

def slot (u : Lit (Fin n)) : Fin (2*n) :=
  ⟨2*u.1.val + if u.2 then 1 else 0,by split <;> omega⟩

def literal (j : Fin (2*n)) : Lit (Fin n) :=
  (⟨j.val/2,by omega⟩,decide (j.val%2 = 1))

@[simp] theorem literal_slot (u : Lit (Fin n)) : literal (slot u) = u := by
  rcases u with ⟨⟨i,h⟩,_|_⟩ <;> simp [literal,slot]; omega

theorem slot_injective : Function.Injective (@slot n) :=
  Function.LeftInverse.injective literal_slot

theorem covers (u : Lit (Fin n)) : u ∈ literals n := by
  exact List.mem_map.mpr ⟨slot u,List.mem_finRange _,literal_slot u⟩

@[simp] theorem count_literals (n : ℕ) : (literals n).length = 2*n := by simp [literals]

abbrev Table (n : ℕ) (W : Type) := Vector (Vector W (2*n)) (2*n)

def atCell (T : Table n W) : Grid (Lit (Fin n)) W :=
  fun u v => T[(slot u).val][(slot v).val]

def material (D : Grid (Lit (Fin n)) W) : Table n W :=
  Vector.ofFn fun i => Vector.ofFn fun j => D (literal i) (literal j)

@[simp] theorem at_material (D : Grid (Lit (Fin n)) W) : atCell (material D) = D := by
  funext u v
  simp [atCell,material]

def mark (o : Ops W) (T : Table n W) (u v : Lit (Fin n)) (w : W) : Table n W :=
  let i := slot u
  let j := slot v
  let row := T[i.val]
  T.set i.val (row.set j.val (o.hi row[j.val] w))

theorem at_mark (o : Ops W) (T : Table n W) (u v : Lit (Fin n)) (w : W) :
    atCell (mark o T u v w) = write o (atCell T) u v w := by
  funext a b
  have eq (x y : Lit (Fin n)) : (slot x).val = (slot y).val ↔ x = y :=
    Fin.val_inj.trans slot_injective.eq_iff
  by_cases h : u = a
  · subst a
    by_cases k : v = b
    · subst b
      simp [atCell,mark,write]
    simp [atCell,mark,write,eq,k,Ne.symm k]
  simp [atCell,mark,write,eq,h,Ne.symm h]

def record (o : Ops W) (T : Table n W) (k : Ban (Fin n) W) :=
  mark o (mark o T k.u (opp k.v) k.w) k.v (opp k.u) k.w

def loadTable (o : Ops W) (bs : List (Ban (Fin n) W)) :=
  bs.foldl (record o) (material (fun _ _ => o.zero))

theorem at_load (o : Ops W) (bs : List (Ban (Fin n) W)) :
    atCell (loadTable o bs) = build o bs := by
  suffices ∀ T, atCell (bs.foldl (record o) T) = bs.foldl (insertBan o) (atCell T) by
    rw [loadTable,this,at_material,build]
  induction bs with
  | nil => intro; rfl
  | cons b bs ih =>
    intro T
    rw [List.foldl_cons,ih,record,at_mark,at_mark]
    rfl

def sweep (o : Ops W) (T : Table n W) (k : Lit (Fin n)) :=
  material (pivot o (atCell T) k)

theorem at_sweeps (o : Ops W) (T : Table n W) (ls : List (Lit (Fin n))) :
    atCell (ls.foldl (sweep o) T) = close o (atCell T) ls := by
  induction ls generalizing T with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons,ih,sweep,at_material]
    rfl

def compute (o : Ops W) (rs : List (Reading (Fin n) W)) :=
  (literals n).foldl (sweep o) (loadTable o (rs.flatMap Reading.bans))

theorem at_compute (o : Ops W) (rs : List (Reading (Fin n) W)) :
    atCell (compute o rs) = prepare o rs (literals n) := by
  rw [compute,at_sweeps,at_load,prepare]

/-- The mask is tabulated, so clients pay once for the row comparisons. -/
def solve (o : Ops W) (rs : List (Reading (Fin n) W)) : W × Vector Bool n :=
  let b := best o (atCell (compute o rs)) (literals n)
  (b.1,Vector.ofFn b.2)

def bits (m : Vector Bool n) (i : Fin n) := m[i.val]

variable {o : Ops W} {val : W → ℝ}

theorem solve_eq (o : Ops W) (rs : List (Reading (Fin n) W)) :
    ((solve o rs).1,bits (solve o rs).2) = best o (prepare o rs (literals n)) (literals n) := by
  simp [solve,at_compute,show ∀ f : Fin n → Bool, bits (Vector.ofFn f) = f by
    intro f; funext i; simp [bits]]

theorem solve_fits (h : Interprets o val) (rs : List (Reading (Fin n) W)) :
    0 ≤ val (solve o rs).1 ∧ Fits val rs (val (solve o rs).1) (bits (solve o rs).2) := by
  have ok := optimum_fits (rs := rs) h covers
  rw [← solve_eq] at ok
  exact ok

theorem solve_iff (h : Interprets o val) (rs : List (Reading (Fin n) W)) (ε : ℝ) :
    val (solve o rs).1 ≤ ε ↔ 0 ≤ ε ∧ ∃ x, Fits val rs ε x := by
  rw [show (solve o rs).1 = critical o (prepare o rs (literals n)) (literals n) from
    congrArg Prod.fst (solve_eq o rs)]
  exact optimum_iff h covers

assert_kernel_only at_mark
assert_kernel_only at_load
assert_kernel_only at_sweeps
assert_kernel_only at_compute
assert_kernel_only solve_eq
assert_kernel_only solve_fits
assert_kernel_only solve_iff

end TetraStereo.Combinatorics.UniversalStereo.Gauge

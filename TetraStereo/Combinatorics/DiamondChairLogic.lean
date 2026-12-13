import Mathlib.Logic.Equiv.Defs
import TetraStereo.KernelOnly

/-! # Indexed chair records with shared sign variables

Fix the root at zero, the previous ring neighbour on axis 0 and the next
on axis 1. We start after this proper-motion normalization. The carbon
positions and unoccupied neighbour sites must all be distinct. A record
has its own coordinates. Only sign variables are shared across records.
-/

namespace TetraStereo.Combinatorics.DiamondChairLogic

abbrev Axis := Fin 4
abbrev Point := Int × Int × Int × Int

def origin : Point := (0, 0, 0, 0)

/-- The direction of travel is fixed by the layer. -/
def step (q : Point) (i : Axis) : Point :=
  let (a,b,c,d) := q
  let s := 1 - 2 * (a+b+c+d)
  match i with
  | 0 => (a+s,b,c,d)
  | 1 => (a,b+s,c,d)
  | 2 => (a,b,c+s,d)
  | 3 => (a,b,c,d+s)

/-- The four unknown labels between the fixed first and last edges. -/
def closed (b c d e : Axis) : Bool :=
  b != 1 && c != b && d != c && e != d && e != 0 &&
    step (step (step (step (step origin 1) b) c) d) e == step origin 0

set_option maxHeartbeats 2000000 in
/-- Even without checking the other contacts, closure and no immediate
retracing force one of two edge words. -/
theorem two_chairs : ∀ b c d e : Axis, closed b c d e = true ↔
    (b = 2 ∨ b = 3) ∧ c = 0 ∧ d = 1 ∧ e = b := by
  decide

structure Chart where
  q : Point
  prev : Axis
  next : Axis

/-- Bit true selects the chair with second edge on axis 2. -/
def chair (p : Bool) : List Chart :=
  let k : Axis := if p then 2 else 3
  let q₁ := step origin 1
  let q₂ := step q₁ k
  let q₃ := step q₂ 0
  let q₄ := step q₃ 1
  let q₅ := step q₄ k
  [⟨origin,0,1⟩, ⟨q₁,1,k⟩, ⟨q₂,k,0⟩, ⟨q₃,0,1⟩, ⟨q₄,1,k⟩, ⟨q₅,k,0⟩]

def axes : List Axis := [0,1,2,3]

def Chart.free (t : Chart) : List Axis :=
  axes.filter fun i => i != t.prev && i != t.next

private def vector : Axis → Int × Int × Int
  | 0 => (1,1,1)
  | 1 => (1,-1,-1)
  | 2 => (-1,1,-1)
  | 3 => (-1,-1,1)

/-- Negative determinant in the (previous, next, methyl, implicit H) chart.
All three vectors reverse on the second layer. -/
def Chart.hand (t : Chart) (i : Axis) : Bool :=
  let (a,b,c) := vector t.prev
  let (d,e,f) := vector t.next
  let (g,h,j) := vector i
  let (x,y,z,w) := t.q
  let det := a*(e*j-f*h) - b*(d*j-f*g) + c*(d*h-e*g)
  decide ((1-2*(x+y+z+w))*det < 0)

def Chart.options (t : Chart) (x : Bool) : List Axis :=
  t.free.filter fun i => t.hand i == x

/-- Every prescribed hand picks exactly one methyl direction. -/
theorem unique_methyl : ∀ p x : Bool,
    ((chair p).take 4).all (fun t => (t.options x).length == 1) = true := by
  decide

/-- Each selected methyl contributes three vacant sites of its own. -/
def Chart.vacancies (t : Chart) (x : Bool) : List Point :=
  (t.options x).flatMap fun i => (axes.erase i).map (step (step t.q i))

/-- The two outside sites per ring carbon include each methyl carbon once.
The other outside sites and the methyl vacancies account for all hydrogens. -/
def resources (p a b c d : Bool) : List Point :=
  let ring := chair p
  ring.map Chart.q ++ ring.flatMap (fun t => t.free.map (step t.q)) ++
    ((ring.zip [a,b,c,d]).flatMap fun tx => tx.1.vacancies tx.2)

set_option maxHeartbeats 4000000 in
/-- Precisely two axial pairs can cause a collision. -/
theorem unshared : ∀ p a b c d : Bool,
    (resources p a b c d).Nodup ↔
      ¬ (a = p ∧ c = p) ∧ ¬ (b = !p ∧ d = !p) := by
  decide

/-- The first sign is repeated at site 2. -/
def Gate (a b c p : Bool) : Prop := (resources p a b a c).Nodup

/-- The unique chair is forced by the first sign, provided the three
inputs are not all equal. -/
theorem gate_iff (a b c p : Bool) :
    Gate a b c p ↔ ¬ (a = b ∧ a = c) ∧ p = !a := by
  rw [Gate, unshared]
  cases a <;> cases b <;> cases c <;> cases p <;> decide

/-- A fresh output wire and one chair choice for each of four records. -/
abbrev Merge := Bool × Bool × Bool × Bool × Bool

def Valid (a b : Bool) (m : Merge) : Prop :=
  let (z,p,q,r,s) := m
  Gate (!a) z false p ∧ Gate (!b) z false q ∧
  Gate a b (!z) r ∧ Gate (!a) (!b) false s

def merge (a b : Bool) : Merge := (a || b, a, b, !a, a)

/-- The four gates enforce a partial sum without overflow. -/
theorem valid_iff (a b : Bool) (m : Merge) :
    Valid a b m ↔ a.toNat + b.toNat = (a || b).toNat ∧ m = merge a b := by
  obtain ⟨z,p,q,r,s⟩ := m
  simp only [Valid, gate_iff, merge, Prod.mk.injEq]
  cases a <;> cases b <;> cases z <;> simp

/-- Fold a running sum over the rest of a column. The last chair tests
that the running bit has reached one. -/
def Chain : Bool → List Bool → List Merge → Bool → Prop
  | a, [], [], p => Gate a false false p
  | a, b :: bs, m :: ms, p => Valid a b m ∧ Chain m.1 bs ms p
  | _, _, _, _ => False

def merges : Bool → List Bool → List Merge
  | _, [] => []
  | a, b :: bs => merge a b :: merges (a || b) bs

theorem chain_iff (a : Bool) (bs : List Bool) (ms : List Merge) (p : Bool) :
    Chain a bs ms p ↔ a.toNat + (bs.map Bool.toNat).sum = 1 ∧
      ms = merges a bs ∧ p = false := by
  induction bs generalizing a ms with
  | nil =>
    cases ms <;> cases a <;> simp [Chain, gate_iff, merges]
  | cons b bs ih =>
    cases ms with
    | nil => simp [Chain, merges]
    | cons m ms =>
      rw [Chain, valid_iff, ih]
      simp only [List.map_cons, List.sum_cons, merges, List.cons.injEq]
      constructor
      · rintro ⟨⟨h, rfl⟩, hs, rfl, rfl⟩
        exact ⟨by rw [← Nat.add_assoc, h]; exact hs, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨h, ⟨rfl, rfl⟩, rfl⟩
        refine ⟨⟨?_, rfl⟩, ?_, rfl, rfl⟩ <;>
          cases a <;> cases b <;> simp [merge] at * <;> omega

abbrev Trace := List Merge × Bool

/-- An empty column requests the impossible triple of zeroes. -/
def Column (xs : List Bool) (w : Trace) : Prop :=
  match xs with
  | [] => w.1 = [] ∧ Gate false false false w.2
  | a :: bs => Chain a bs w.1 w.2

def witness : List Bool → Trace
  | [] => ([], false)
  | a :: bs => (merges a bs, false)

/-- Each exact-one assignment extends in precisely one way, including
all intermediate wires and every individual chair choice. -/
theorem column_iff (xs : List Bool) (w : Trace) :
    Column xs w ↔ (xs.map Bool.toNat).sum = 1 ∧ w = witness xs := by
  obtain ⟨ms,p⟩ := w
  cases xs <;> simp [Column, gate_iff, chain_iff, witness]

variable {I R : Type}

/-- Each column lists incident row indices. The same row bit is used
across columns, even for rows with identical incidences. -/
def Covers (cols : I → List R) (bits : R → Bool) : Prop :=
  ∀ i, (((cols i).map bits).map Bool.toNat).sum = 1

def Linked (cols : I → List R) (x : (R → Bool) × (I → Trace)) : Prop :=
  ∀ i, Column ((cols i).map x.1) (x.2 i)

/-- Projection to the indexed choices is a bijection. The reference bit
is fixed to false throughout. An empty family leaves every row free. -/
def indexedEquiv (cols : I → List R) :
    {x // Linked cols x} ≃ {bits // Covers cols bits} where
  toFun x := ⟨x.val.1, fun i => ((column_iff _ _).mp (x.property i)).1⟩
  invFun b := ⟨(b.val, fun i => witness ((cols i).map b.val)),
    fun i => (column_iff _ _).mpr ⟨b.property i, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext rfl (funext fun i => ((column_iff _ _).mp (x.property i)).2.symm)
  right_inv _ := rfl

assert_kernel_only TetraStereo.Combinatorics.DiamondChairLogic.two_chairs
assert_kernel_only TetraStereo.Combinatorics.DiamondChairLogic.unique_methyl
assert_kernel_only TetraStereo.Combinatorics.DiamondChairLogic.unshared
assert_kernel_only TetraStereo.Combinatorics.DiamondChairLogic.gate_iff
assert_kernel_only TetraStereo.Combinatorics.DiamondChairLogic.valid_iff
assert_kernel_only TetraStereo.Combinatorics.DiamondChairLogic.chain_iff
assert_kernel_only TetraStereo.Combinatorics.DiamondChairLogic.column_iff
assert_kernel_only TetraStereo.Combinatorics.DiamondChairLogic.indexedEquiv

end TetraStereo.Combinatorics.DiamondChairLogic

import TetraStereo.Combinatorics.HexagonRuntimeQueries

/-!
# Metering the geometric screens

Fixed tuples suffice for all arithmetic tests, including the rational
segment and signed-volume tests. The number of open-ray indices per
parent is exactly twice the square of the number of labels. Checking
one open ray also requires a separate scan through all carbon positions.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime
variable {I : Type} [Fintype I]

def openM (q : I → P) (i : I) (k : Index I) :=
  (unitOp (decide (Directions (q k.1-q i) (q k.2.1-q i)))).and
    (every I fun l => unitOp (decide (q l ≠ q i + direction q i k)))

theorem openM_out (q : I → P) (i : I) (k : Index I) :
    (openM q i k).out = true ↔ OpenRay q i k := by
  simp only [openM,andM_out,every,unitOp,decide_eq_true_eq,OpenRay]

def openCost (n : ℕ) := 1 + loop n 1 + 1

theorem openM_steps (q : I → P) (i : I) (k : Index I) :
    (openM q i k).steps = openCost (Fintype.card I) := by
  simp only [openM,Meter.and,Meter.both,every,unitOp,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rfl

variable [DecidableEq I] (G : I → I → Prop) [DecidableRel G] (hands : List (Hand I))

def validM (b : Bool) (q : I → P) :=
  (every I fun i => every I fun j => unitOp (decide (q i = q j → i = j))).and
  ((every I fun i => every I fun j =>
    unitOp (decide (G i j → dot (q i - q j) (q i - q j) = 1))).and
  ((every I fun i => every I fun j => every I fun k =>
    unitOp (decide (G i j → G i k → j ≠ k → dot (q j - q k) (q j - q k) = 8/3))).and
  ((every I fun i => every I fun j => every I fun k => every I fun l =>
    unitOp (decide (G i j → G k l → (i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) →
      hit (q j - q i) (q l - q k) (q k - q i) = false))).and
  (forAll hands fun h => unitOp (decide (if b then
      0 < volume (q h.a-q h.x) (q h.b-q h.x) (q h.c-q h.x)
    else volume (q h.a-q h.x) (q h.b-q h.x) (q h.c-q h.x) < 0))))))

def acceptsM (q : I → P) := (validM G hands true q).or (validM G hands false q)

theorem validM_out (b : Bool) (q : I → P) :
    (validM G hands b q).out = decide (Valid G hands b q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [validM,andM_out,every,unitOp,forAll,List.all_eq_true,decide_eq_true_eq,Valid,Apart]

theorem acceptsM_out (q : I → P) : (acceptsM G hands q).out = accepts G hands q := by
  apply Bool.eq_iff_iff.mpr
  simp only [acceptsM,Meter.or,Meter.both,validM_out,accepts,Bool.or_eq_true,decide_eq_true_eq]

def validCost (n h : ℕ) :=
  let pairs := loop n (loop n 1)
  let triples := loop n pairs
  let quads := loop n triples
  pairs + (pairs + (triples + (quads + loop h 1 + 1) + 1) + 1) + 1

def acceptCost (n h : ℕ) := validCost n h + validCost n h + 1

theorem validM_steps (b : Bool) (q : I → P) :
    (validM G hands b q).steps = validCost (Fintype.card I) hands.length := by
  simp only [validM,Meter.and,Meter.both,every,forAll,unitOp,cells_const,
    Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rfl

theorem acceptsM_steps (q : I → P) :
    (acceptsM G hands q).steps = acceptCost (Fintype.card I) hands.length := by
  simp only [acceptsM,Meter.or,Meter.both,validM_steps,acceptCost]

def capM (q : I → P) :=
  (every I fun i => every I fun j =>
    unitOp (decide (i ≠ j → ¬ G i j → 23716 < gapQ (q i) (q j)))).and
  ((every I fun i => every (Index I) fun k => impliesM (openM q i k)
    (every I fun j => unitOp (decide (i ≠ j → 30361 < gapQ (tipQ q i k) (q j))))).and
  (every I fun i => every (Index I) fun k => impliesM (openM q i k)
    (every I fun j => every (Index I) fun l => impliesM (openM q j l)
      (unitOp (decide (i ≠ j → 33856 < gapQ (tipQ q i k) (tipQ q j l)))))))

theorem capM_out (q : I → P) : (capM G q).out = decide (CapValid G q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [capM,andM_out,impliesM_out,every,unitOp,openM_out,decide_eq_true_eq,CapValid]

def contactCost (n : ℕ) :=
  let indices := n*(n*2)
  let o := openCost n
  let cc := loop n (loop n 1)
  let ch := loop n (loop indices (o + loop n 1 + 1))
  let hh := loop n (loop indices (o + loop n (loop indices (o + 1 + 1)) + 1))
  cc + (ch + hh + 1) + 1

theorem capM_steps (q : I → P) : (capM G q).steps = contactCost (Fintype.card I) := by
  simp only [capM,Meter.and,impliesM,Meter.both,every,unitOp,openM_steps,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Index,Fintype.card_prod,Fintype.card_bool]
  rfl

assert_kernel_only openM_out
assert_kernel_only validM_out
assert_kernel_only validM_steps
assert_kernel_only acceptsM_out
assert_kernel_only acceptsM_steps
assert_kernel_only capM_out
assert_kernel_only capM_steps

end TetraStereo.Combinatorics.HexagonCage.Runtime

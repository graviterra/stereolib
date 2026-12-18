import TetraStereo.Combinatorics.UniversalMolClarPhysicalMatrix50

/-! # Evaluation by edge exclusions

The cut mask holds the measured X sites. The other stored bits
mark Z spectators. A singlet-product polynomial is nonzero at
this grid point exactly when its edge mask is disjoint from the
mask of unequal spectator pairs.
-/
namespace TetraStereo.Clar.Physical.Tile
open Finset Quantum Patch50 Packed MvPolynomial
open scoped Classical

def number : Site → ℕ := Sum.elim (fun k => 25+k.val) (fun k => k.val)

theorem numbered : Function.Injective number := by
  have p : ∀ i j, number i = number j → i = j := by decide +kernel
  exact fun _ _ => p _ _

def bits (c : ℕ) (i : Site) := c.testBit (number i)

def pattern (i j : Site) := (2^number i) ||| (2^number j)

theorem at_site (i j : Site) : bits (pattern i j) = xmask i j := by
  funext k
  simp only [bits,pattern,Nat.testBit_or,Nat.testBit_two_pow,xmask,
    numbered.eq_iff,eq_comm (a := i),eq_comm (a := j)]
  by_cases a : k = i <;> simp [a]

def forbidden (c z k : ℕ) :=
  if c.testBit k then 0 else
    (((z >>> 25) ^^^ (if z.testBit k then 2^25-1 else 0)) &&& ((c >>> 25) ^^^ (2^25-1)))

theorem on_edge (c z : ℕ) (k l : Idx) :
    (forbidden c z k.val).testBit l.val = false ↔
    bits c (.inl l) = true ∨ bits c (.inr k) = true ∨ bits z (.inl l) = bits z (.inr k) := by
  change _ ↔ c.testBit (25+l.val) = true ∨ c.testBit k.val = true ∨
    z.testBit (25+l.val) = z.testBit k.val
  have t : Nat.testBit 33554431 l.val = true := (Nat.testBit_two_pow_sub_one 25 l.val).trans
    (decide_eq_true l.isLt)
  cases p : c.testBit k.val <;> cases q : z.testBit k.val <;>
    cases r : z.testBit (25+l.val) <;> simp [forbidden,p,q,r,t]

noncomputable def point (c z : ℕ) (i : Site) : ℂ :=
  if bits c i then 0 else if bits z i then 1 else -1

theorem grid_point (c z : ℕ) (i : Site) : point c z i ∈ grid := by
  unfold point
  split_ifs <;> simp [grid]

theorem bond_test (c z : ℕ) (k l : Idx) :
    eval (point c z) (bond l k) ≠ 0 ↔ (forbidden c z k.val).testBit l.val = false := by
  rw [on_edge]
  cases p : bits c (.inl l) <;> cases q : bits c (.inr k) <;>
    cases r : bits z (.inl l) <;> cases t : bits z (.inr k) <;>
      norm_num [bond,point,p,q,r,t]

theorem dimer_test (c z : ℕ) {f : Equiv.Perm Idx} {d : Record}
    (k : ∀ i, f i = row 24 5 d i) :
    eval (point c z) (dimer f) ≠ 0 ↔ accept d (block (forbidden c z)) = true := by
  rw [dimer,map_prod,prod_ne_zero_iff,accept_iff]
  simp only [mem_univ,true_implies,bond_test,k]

def side (b : ℕ) (d : Six.Side) := accept d.p b && accept d.q b

theorem left (k : Test) (c z : ℕ) :
    eval (point c z) (dimer (trade k).p * dimer (trade k).q) ≠ 0 ↔
      side (block (forbidden c z)) (witnesses k).left = true := by
  rw [map_mul,mul_ne_zero_iff,side,Bool.and_eq_true]
  exact and_congr (dimer_test c z (fun i => (trade_matches k i).1))
    (dimer_test c z (fun i => (trade_matches k i).2.1))

theorem right (k : Test) (c z : ℕ) :
    eval (point c z) (dimer (trade k).r * dimer (trade k).s) ≠ 0 ↔
      side (block (forbidden c z)) (witnesses k).right = true := by
  rw [map_mul,mul_ne_zero_iff,side,Bool.and_eq_true]
  exact and_congr (dimer_test c z (fun i => (trade_matches k i).2.2.1))
    (dimer_test c z (fun i => (trade_matches k i).2.2.2))

assert_kernel_only at_site
assert_kernel_only bond_test
assert_kernel_only left
assert_kernel_only right
end TetraStereo.Clar.Physical.Tile

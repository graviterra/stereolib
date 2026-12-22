import TetraStereo.Combinatorics.FourLawYAudit

namespace TetraStereo.Four.Law.Spectral.Split
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Abstract registered channels on the twelve step labels. Pair costs
two sites and either triple costs three. No binary realizability is assumed. -/
abbrev Channel12 := ZMod 12 → ℕ

def pair : Channel12 := ![1,0,0,1,0,0,1,0,0,1,0,0]
def A : Channel12 := ![7,8,4,4,2,4,5,4,4,4,2,4]
def B : Channel12 := ![7,6,2,4,4,6,5,2,2,4,4,6]

def cross (x y : Channel12) (d : ZMod 12) :=
  ∑ i, x i * y (i+d)

def folded (x : Channel12) (i : ZMod 12) := x i + x (i+6)

/-- Exactly the nontrivial anchored products allowed by six sites.
All products of pairs coincide automatically because the pair channel is shared. -/
theorem six_products :
    (∑ i, A i) = ∑ i, B i ∧
    (∀ d, cross A pair d = cross B pair d) ∧
    (∀ d, cross A A d = cross B B d) ∧
    A 0 ≠ A 6 ∧ B 0 ≠ B 6 := by decide +kernel

/-- No shift makes the folded cross-correlation even, already at lag one. -/
theorem no_center : ∀ c : ZMod 12,
    cross (folded A) (folded B) (c+1) ≠ cross (folded A) (folded B) (c-1) := by
  decide +kernel

theorem three_triples :
    (∑ i, A i ^ 2 * A (i+1)) = 1228 ∧ (∑ i, B i ^ 2 * B (i+1)) = 1208 := by
  decide +kernel

assert_kernel_only six_products
assert_kernel_only no_center
assert_kernel_only three_triples
#print axioms six_products
#print axioms no_center
#print axioms three_triples

end
end TetraStereo.Four.Law.Spectral.Split

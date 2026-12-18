import TetraStereo.Combinatorics.UniversalMolResonanceExchangeDistance
import TetraStereo.Combinatorics.UniversalMolResonanceOctahedronCount

/-!
# An auxiliary directed tetrahedron for the twelve exchange weights

Each directed vertex indexes a loop, not a spin site. Reverse the sign
of the last three gaps so every edge contributes once at each end with
opposite signs. Count stationary 0/1 Hamiltonians for the same fixed D,
even if an edge deletion makes D unavailable in the restricted basis.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
namespace Flow
open Finset

def arc (e : Edge) : Cycle × Cycle :=
  match e.1.val,e.2.val with
  | 0,1 => (0,1)
  | 0,2 => (1,2)
  | 0,4 => (2,3)
  | 0,5 => (3,0)
  | 1,2 => (2,0)
  | 1,3 => (3,2)
  | 1,5 => (1,3)
  | 2,3 => (0,3)
  | 2,4 => (3,1)
  | 3,4 => (1,0)
  | 3,5 => (2,1)
  | 4,5 => (0,2)
  | _,_ => (0,0)

theorem complete :
    (model.map arc).Nodup ∧ (∀ i j : Cycle, (i,j) ∈ model.map arc ↔ i ≠ j) ∧
    (∀ k, arc (twins k).1 = (arc (twins k).2).swap) := by decide +kernel

def outgoing (i : Cycle) := model.filter fun e => (arc e).1 == i
def incoming (i : Cycle) := model.filter fun e => (arc e).2 == i

theorem incidences : ∀ i,
    (outgoing i).Perm (edges (if i = 0 then pos i else neg i)) ∧
    (incoming i).Perm (edges (if i = 0 then neg i else pos i)) := by decide +kernel

noncomputable def divergence (J : Weight) (i : Cycle) : ℝ :=
  ((outgoing i).map J).sum - ((incoming i).map J).sum

theorem directed (J : Weight) (i : Cycle) :
    divergence J i = if i = 0 then gap J i else -gap J i := by
  obtain ⟨a,b⟩ := incidences i
  rw [divergence,(a.map J).sum_eq,(b.map J).sum_eq]
  split_ifs <;> simp [edges,gap,cost,add_assoc]

theorem circulation (J : Weight) : stable J ↔ ∀ i, divergence J i = 0 := by
  rw [stable_iff]
  apply forall_congr'
  intro i
  rw [directed]
  split <;> simp

/-- Q lists the absent edges. Every remaining exchange has weight one. -/
def bit (Q : Finset Edge) (e : Edge) : ℕ := if e ∈ Q then 0 else 1
noncomputable def binary (Q : Finset Edge) : Weight := fun e => bit Q e
def number (Q : Finset Edge) (m : Matching) :=
  bit Q m.1 + bit Q m.2.1 + bit Q m.2.2
def test (Q : Finset Edge) : Bool :=
  decide (∀ i, number Q (pos i) = number Q (neg i))

theorem test_iff (Q : Finset Edge) : test Q ↔ stable (binary Q) := by
  simp only [test,decide_eq_true_eq,stable_iff,gap,sub_eq_zero]
  apply forall_congr'
  intro i
  unfold cost binary number
  norm_cast

def stationary := model.toFinset.powerset.filter fun q => test q
def both := losses.filter fun q => test q

theorem stationary_iff (Q : Finset Edge) :
    Q ∈ stationary ↔ Q ⊆ model.toFinset ∧ stable (binary Q) := by
  rw [stationary,mem_filter,mem_powerset,test_iff]

theorem both_iff (Q : Finset Edge) :
    Q ∈ both ↔ Q ∈ stationary ∧ Ambiguous (retained Q) := by
  rw [both,mem_filter,test_iff,← exact_losses,stationary_iff]
  tauto

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem count : stationary.card = 152 ∧ both.card = 7 := by decide +kernel

assert_kernel_only complete
assert_kernel_only incidences
assert_kernel_only directed
assert_kernel_only circulation
assert_kernel_only test_iff
assert_kernel_only stationary_iff
assert_kernel_only both_iff
assert_kernel_only count
end Flow
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron

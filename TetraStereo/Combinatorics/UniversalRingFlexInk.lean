import TetraStereo.Combinatorics.UniversalRingFlexRegular
import TetraStereo.Combinatorics.UniversalRingFlexSparse
import TetraStereo.Combinatorics.UniversalRingFlexSquare

/-!
# Every dihedral subgroup occurs with just two directed edge colours

Colour the orbit of one directed edge. On a regular polygon, an ambient
group element preserves these colours exactly when it is in the chosen
subgroup. Thus the free-orbit lower bound is attained within the
distance-table model, with no extra vertex labels.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open Universal.Choice.Orbit Equiv Recover

variable {n : ℕ} [NeZero n]
def flag (H : Subgroup (DihedralGroup n)) (i j : ZMod n) :=
  ∃ a ∈ H, act n a 0 = i ∧ act n a 1 = j

open scoped Classical in
def ink (H : Subgroup (DihedralGroup n)) : Marking (ZMod n) where
  kind _ := 0
  bond i j := if cycle i j then (if flag H i j then 1 else 2) else 0

omit [NeZero n] in
theorem ink_cycle (H : Subgroup (DihedralGroup n)) : MarkedCycle (ink H) := by
  intro i j
  by_cases b : cycle i j <;> by_cases f : flag H i j <;> simp [ink,b,f]

omit [NeZero n] in
theorem carry_flag {H : Subgroup (DihedralGroup n)} {g : DihedralGroup n} (hg : g ∈ H)
    {i j : ZMod n} (e : flag H i j) : flag H (act n g i) (act n g j) := by
  obtain ⟨a,h,rfl,rfl⟩ := e
  exact ⟨g*a,H.mul_mem hg h,by rw [map_mul]; rfl,by rw [map_mul]; rfl⟩

theorem ink_iff (hn : 5 ≤ n) (H : Subgroup (DihedralGroup n)) (g : DihedralGroup n) :
    act n g ∈ stabilizer (ink H) (table (regular n)) ↔ g ∈ H := by
  have edge : cycle (0 : ZMod n) 1 := Or.inr (zero_add _).symm
  have start : flag H 0 1 := ⟨1,H.one_mem,by simp,by simp⟩
  constructor
  · intro h
    have eq := h.1.2 0 1
    have f : flag H (act n g 0) (act n g 1) := by
      by_contra neg
      simp [ink,act_adj,edge,start,neg] at eq
    obtain ⟨a,ha,e0,e1⟩ := f
    rwa [← edge_free hn a g e0 e1]
  intro hg
  refine ⟨⟨fun _ => rfl,fun i j => ?_⟩,regular_preserved _ _⟩
  have same : flag H (act n g i) (act n g j) ↔ flag H i j :=
    ⟨fun v => by simpa using carry_flag (H.inv_mem hg) v,carry_flag hg⟩
  have adj := act_adj g i j
  simp only [ink]
  split_ifs <;> first | rfl | tauto

theorem acts_inside (n : ℕ) [NeZero n] (a : DihedralGroup n) :
    act n a ∈ candidates cycle (regular n) := ⟨act_adj a,regular_preserved n a⟩

theorem ink_compare (hn : 5 ≤ n) (H : Subgroup (DihedralGroup n)) {E : Table (ZMod n)}
    (asym : free E) (a b : DihedralGroup n) :
    observes (orbit (ink H)) E (act n a) = observes (orbit (ink H)) E (act n b) ↔
      a * b⁻¹ ∈ H := by
  rw [comparison (orbit_faithful _) asym (acts_inside n a) (acts_inside n b),
    ← map_inv,← map_mul,ink_iff hn]

/-- Any successful fixed-address experiment, even just for this family
of two-colour markings, requires at least twice the square root of n
readings of relabelled copies of a single asymmetric table. -/
theorem ring_lower (hn : 5 ≤ n) {E : Table (ZMod n)} (asym : free E)
    (B : Finset (DihedralGroup n))
    (test : ∀ H J : Subgroup (DihedralGroup n),
      (∀ a ∈ B, ∀ b ∈ B,
        observes (orbit (ink H)) E (act n a) = observes (orbit (ink H)) E (act n b) ↔
        observes (orbit (ink J)) E (act n a) = observes (orbit (ink J)) E (act n b)) →
      stabilizer (ink H) (table (regular n)) = stabilizer (ink J) (table (regular n))) :
    4*n ≤ B.card^2 := by
  apply Square.lower
  intro H J data
  have eq := test H J (fun a ha b hb => by
    rw [ink_compare hn H asym,ink_compare hn J asym]
    exact data a ha b hb)
  ext g
  rw [← ink_iff hn H,← ink_iff hn J,eq]

assert_kernel_only ink_cycle
assert_kernel_only carry_flag
assert_kernel_only ink_iff
assert_kernel_only acts_inside
assert_kernel_only ink_compare
assert_kernel_only ring_lower

end
end TetraStereo.Combinatorics.RingBoundary.Flex

import TetraStereo.Combinatorics.UniversalPackingReconstruct
import TetraStereo.Combinatorics.UniversalPackingSpan
import TetraStereo.Combinatorics.UniversalPackingField

/-!
# A simultaneous square-root certificate for every regular open problem

Every coordinate of the same corrected drawing lies in one common tower,
including coordinates used in many rings. Height is bounded by the number
of site writes, independent of the number of angles or contact tests.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type}

theorem correct_field {n : ℕ} {K : Subfield ℝ} {p : I → V}
    (h : QuadraticTower n K) (a : ∀ i, InField K (p i)) (r : Step I) :
    ∃ L, QuadraticTower (n+1) L ∧ K ≤ L ∧ InField L (correct r p) := by
  rcases r with ⟨i,k⟩
  cases k with
  | one j u => exact mono_field u h (a i) (a j)
  | two j k u v => exact duo_field u v h (a i) (a j) (a k)
  | three j k l u v w => exact tri_field u v w h (a i) (a j) (a k) (a l)

variable [DecidableEq I] (rs : List (Step I))

theorem reconstruct_tower (z : UniversalStereo.Coord I → ℚ) :
    ∃ K, QuadraticTower rs.length K ∧ ∀ i, InField K (reconstruct rs z i) := by
  induction rs with
  | nil =>
    exact ⟨⊥,.base,fun i j => SubfieldClass.ratCast_mem _ (z (i,j))⟩
  | cons r rs ih =>
    obtain ⟨K,h,g⟩ := ih
    obtain ⟨L,t,le,b⟩ := correct_field h g r
    refine ⟨L,t,?_⟩
    intro i
    change InField L (Function.update (reconstruct rs z) r.site (correct r (reconstruct rs z)) i)
    by_cases e : i = r.site
    · rw [e,Function.update_self]
      exact b
    rw [Function.update_of_ne e]
    exact (g i).mono le

def ShortField (n : ℕ) (p : I → V) : Prop :=
  ∃ K, QuadraticTower n K ∧ (∀ i, InField K (p i)) ∧
    ∃ s : Finset ℝ, s.card ≤ 2^n ∧ ∀ a ∈ K, a ∈ Submodule.span ℚ (s : Set ℝ)

theorem reconstruct_field (z : UniversalStereo.Coord I → ℚ) :
    ShortField rs.length (reconstruct rs z) := by
  obtain ⟨K,h,g⟩ := reconstruct_tower rs z
  exact ⟨K,h,g,h.span⟩

theorem tower_witness (ord : Ordered rs) {p : I → V} (sol : Satisfies rs p)
    (reg : Regular rs p) {U : Set (I → V)} (o : IsOpen U) (m : p ∈ U) :
    ∃ z, reconstruct rs z ∈ U ∧ Satisfies rs (reconstruct rs z) ∧
      Regular rs (reconstruct rs z) ∧ ShortField rs.length (reconstruct rs z) := by
  obtain ⟨z,u,f,g⟩ := (reconstruct_iff rs ord o).mp ⟨p,m,sol,reg⟩
  exact ⟨z,u,f,g,reconstruct_field rs z⟩

assert_kernel_only correct_field
assert_kernel_only reconstruct_tower
assert_kernel_only reconstruct_field
assert_kernel_only tower_witness
end
end TetraStereo.Combinatorics.Universal.Packing

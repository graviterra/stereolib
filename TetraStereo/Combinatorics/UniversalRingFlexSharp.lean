import TetraStereo.Combinatorics.UniversalRingFlexOptimal

/-! # Matching upper and lower bounds for a single observable

At a regular centre a fixed set of relabellings must work even if the
only possible unknown markings are the two-colour directed-edge examples.
For square sizes this restricted problem already attains the full cost.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open Universal.Choice.Orbit Equiv Recover

variable {n : ℕ} [NeZero n] {E : Table (ZMod n)} {Q : Finset (Perm (ZMod n))}

def Determines (E : Table (ZMod n)) (Q : Finset (Perm (ZMod n))) :=
  (∀ a ∈ Q, a ∈ candidates cycle (regular n)) ∧
  ∀ H J : Subgroup (DihedralGroup n),
    (∀ a ∈ Q, ∀ b ∈ Q,
      observes (orbit (ink H)) E a = observes (orbit (ink H)) E b ↔
      observes (orbit (ink J)) E a = observes (orbit (ink J)) E b) →
    stabilizer (ink H) (table (regular n)) = stabilizer (ink J) (table (regular n))

theorem Resolves.determines (res : Resolves (candidates cycle (regular n)) Q)
    (asym : free E) : Determines E Q := by
  refine ⟨res.1,fun H J data => res.2 _ _ ((ink_cycle H).sub _) ((ink_cycle J).sub _) ?_⟩
  intro a ha b hb
  rw [← comparison (orbit_faithful (ink H)) asym (res.1 a ha) (res.1 b hb),
    ← comparison (orbit_faithful (ink J)) asym (res.1 a ha) (res.1 b hb)]
  exact data a ha b hb

theorem Determines.lower (hn : 5 ≤ n) (asym : free E) (success : Determines E Q) :
    4*n ≤ Q.card^2 := by
  let B := Finset.univ.filter (fun x => act n x ∈ Q)
  have eq : B.image (act n) = Q := by
    ext g
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp ha).2
    intro hg
    obtain ⟨a,e⟩ := act_onto hn g (fun i j => ((success.1 g hg).1 i j).mpr)
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ hg⟩,e⟩
  have size : B.card = Q.card := by
    rw [← eq]
    exact (Finset.card_image_of_injective _ (show Function.Injective (act n) from
      fun _ _ e => edge_free hn _ _ (Equiv.congr_fun e 0) (Equiv.congr_fun e 1))).symm
  rw [← size]
  apply ring_lower hn asym
  intro H J data
  apply success.2 H J
  rw [← eq]
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  exact data x hx y hy

theorem sharp (hn : 5 ≤ n) {w : ℕ} (sq : n = w^2)
    {U : Set (ZMod n → V)} (hu : IsOpen U) (hp : regular n ∈ U) :
    ∃ Q : Finset (Perm (ZMod n)), Q.card = 2*w ∧
      (∃ᶠ q in 𝓝 (regular n), SparseRun (regular n) U Q q) ∧
      ∀ E : Table (ZMod n), free E → Determines E Q ∧
        ∀ T, Determines E T → Q.card ≤ T.card := by
  obtain ⟨Q,le,res,works⟩ := square_ring hn (regular_inj n) (regular_edges n) hu hp sq
  have cost {P : Table (ZMod n)} (freeP : free P) {T} (h : Determines P T) : 2*w ≤ T.card := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [mul_pow,← sq]
    exact h.lower hn freeP
  obtain ⟨q,_,_,_,tags,_⟩ := works.exists
  have freeq := tag_free tags
  exact ⟨Q,le_antisymm le (cost freeq (res.determines freeq)),works,
    fun _ asym => ⟨res.determines asym,fun _ h => le.trans (cost asym h)⟩⟩

assert_kernel_only Resolves.determines
assert_kernel_only Determines.lower
assert_kernel_only sharp

end
end TetraStereo.Combinatorics.RingBoundary.Flex

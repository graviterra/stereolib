import TetraStereo.Combinatorics.UniversalRingFlexResult
import TetraStereo.Combinatorics.UniversalRingFlexLower

/-! # Separating samples lift to irregular rings

A sample need not contain every possible quotient. It suffices to
generate the answer from all the positive quotient tests. Precision is
preserved when the known ambient symmetry shrinks at an irregular shape.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open Universal.Choice.Orbit Equiv Recover

variable {M G : Type} [Group M] [Group G]

def Resolves (K : Subgroup G) (Q : Finset G) : Prop :=
  (∀ a ∈ Q, a ∈ K) ∧ ∀ H J : Subgroup G, H ≤ K → J ≤ K →
    (∀ a ∈ Q, ∀ b ∈ Q, a*b⁻¹ ∈ H ↔ a*b⁻¹ ∈ J) → H = J

theorem restrict_sample [DecidableEq M] [DecidableEq G] (f : M →* G) (K : Subgroup G)
    (onto : ∀ g ∈ K, ∃ x, f x = g) {B : Finset M} (sep : Separates B) :
    ∃ Q : Finset G, Q.card ≤ B.card ∧ Resolves K Q := by
  obtain ⟨C,size,inside,keep⟩ := compress (K.comap f) B
  refine ⟨C.image f,Finset.card_image_le.trans size,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact inside x hx
  intro H J h j data
  have eq : H.comap f = J.comap f := by
    apply sep
    intro a ha b hb
    by_cases mem : a*b⁻¹ ∈ K.comap f
    · obtain ⟨c,hc,d,hd,e⟩ := keep a ha b hb mem
      rw [← e,Subgroup.mem_comap,Subgroup.mem_comap,map_mul,map_inv]
      exact data _ (Finset.mem_image_of_mem _ hc) _ (Finset.mem_image_of_mem _ hd)
    exact iff_of_false (fun z => mem (h z)) (fun z => mem (j z))
  ext g
  by_cases mem : g ∈ K
  · obtain ⟨x,rfl⟩ := onto g mem
    change x ∈ H.comap f ↔ x ∈ J.comap f
    rw [eq]
  exact iff_of_false (fun z => mem (h z)) (fun z => mem (j z))

variable {Y I : Type} [DecidableEq Y] [Fintype I] [DecidableEq I]
  {bond : I → I → Prop} {p : I → V} {m : Marking I} {read : Table I → Y}

/-- The finite set of recorded positive differences generates the entire
unknown subgroup, even if many of its elements were never tested. -/
theorem recover_sparse {Q : Finset (Perm I)} (res : Resolves (candidates bond p) Q)
    {E : Table I} (asym : free E) (faith : Faithful m read)
    (sub : stabilizer m (table p) ≤ candidates bond p) :
    Subgroup.closure (↑(decodeRuler Q (observes read E)) : Set (Perm I)) =
      stabilizer m (table p) := by
  let J := Subgroup.closure (↑(decodeRuler Q (observes read E)) : Set (Perm I))
  have le : J ≤ stabilizer m (table p) := by
    unfold J
    rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨a,ha,b,hb,e,rfl⟩ := (decodeRuler_iff _ _ _).mp hg
    exact (comparison faith asym (res.1 a ha) (res.1 b hb)).mp e
  apply res.2 J _ (le.trans sub) sub
  intro a ha b hb
  refine ⟨fun h => le h,fun h => Subgroup.subset_closure ?_⟩
  exact (decodeRuler_iff _ _ _).mpr
    ⟨a,ha,b,hb,(comparison faith asym (res.1 a ha) (res.1 b hb)).mpr h,rfl⟩

assert_kernel_only restrict_sample
assert_kernel_only recover_sparse

end
end TetraStereo.Combinatorics.RingBoundary.Flex

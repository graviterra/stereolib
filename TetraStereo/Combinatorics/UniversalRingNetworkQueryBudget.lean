import TetraStereo.Combinatorics.UniversalRingNetworkCriterion

/-!
# A logarithmic bound for the joint correspondence test

A new pose only needs to dislodge one candidate still fixing all
earlier poses. When it does, its stabilizer in the remaining subgroup
has at most half as many elements. The same small collection of poses
works for every possible hidden marking.

The bound counts reference poses in addition to the anchor. A test
also uses their copies under a candidate. This does not bound the
number of candidate tests or the cost of finding a useful pose.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open Equiv Set HexagonStrip Universal.Choice.Orbit Recover Flex

variable {I : Type} {K H : Subgroup (Perm I)} {X : Set (Table I)}

/-- Fixing one more table before the rest. -/
private theorem blind_insert (K : Subgroup (Perm I)) (E : Table I) (X : Set (Table I)) :
    blind K (insert E X) = blind (blind K {E}) X := by
  ext g
  change (g ∈ K ∧ ∀ F ∈ insert E X, g ∈ mask F) ↔
    (g ∈ K ∧ ∀ F ∈ ({E} : Set (Table I)), g ∈ mask F) ∧ ∀ F ∈ X, g ∈ mask F
  simp [and_assoc]

variable [Fintype I]

/-- Two disjoint copies of the smaller subgroup fit in the old one. -/
private theorem halves (sub : H ≤ K) {a : Perm I} (ha : a ∈ K) (lost : a ∉ H) :
    2 * Nat.card H ≤ Nat.card K := by
  let f : Bool × H → K := fun t =>
    if t.1 then ⟨a * t.2.val,K.mul_mem ha (sub t.2.property)⟩
    else ⟨t.2.val,sub t.2.property⟩
  have disjoint (x y : H) (e : a * x.val = y.val) : False := by
    have u := H.mul_mem y.property (H.inv_mem x.property)
    rw [← e,mul_inv_cancel_right] at u
    exact lost u
  have inj : Function.Injective f := by
    rintro ⟨b,x⟩ ⟨c,y⟩ eq
    have e := congrArg Subtype.val eq
    cases b <;> cases c
    · exact Prod.ext rfl (Subtype.ext e)
    · exact (disjoint y x e.symm).elim
    · exact (disjoint x y e).elim
    · exact Prod.ext rfl (Subtype.ext (mul_left_cancel (a := a) e))
  simpa only [Nat.card_prod,show Nat.card Bool = 2 by simp] using
    Nat.card_le_card_of_injective f inj

private theorem budget_aux (X : Set (Table I)) (n : ℕ) (K : Subgroup (Perm I))
    (bound : Nat.card K ≤ n) :
    ∃ P : Finset (Table I), (↑P : Set (Table I)) ⊆ X ∧ blind K ↑P = blind K X ∧
      2 ^ P.card * Nat.card (blind K X) ≤ Nat.card K := by
  classical
  induction n generalizing K with
  | zero =>
    exact (Nat.not_lt_of_ge bound (show 0 < Nat.card K from Nat.card_pos)).elim
  | succ n ih =>
    by_cases found : ∃ a ∈ K, ∃ E ∈ X, a ∉ mask E
    · obtain ⟨a,ha,E,hE,ne⟩ := found
      let H := blind K {E}
      have small : 2 * Nat.card H ≤ Nat.card K :=
        halves (show H ≤ K from fun _ h => h.1) ha
          (fun h => ne (h.2 E (mem_singleton _)))
      have pos : 0 < Nat.card H := Nat.card_pos
      obtain ⟨P,sub,same,low⟩ := ih H (by omega)
      have idX : blind K X = blind H X := by
        simpa only [insert_eq_of_mem hE] using blind_insert K E X
      refine ⟨insert E P,?_,?_,?_⟩
      · rw [Finset.coe_insert]
        exact insert_subset hE sub
      · rw [Finset.coe_insert,blind_insert,idX]
        exact same
      · rw [idX]
        calc
          _ ≤ 2 ^ (P.card+1) * Nat.card (blind H X) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
              (Finset.card_insert_le E P))
          _ = 2 * (2 ^ P.card * Nat.card (blind H X)) := by
            rw [pow_succ,mul_comm (2 ^ P.card),mul_assoc]
          _ ≤ 2 * Nat.card H := Nat.mul_le_mul_left 2 low
          _ ≤ _ := small
    · have same : blind K X = K := by
        exact le_antisymm (fun _ h => h.1) (fun g h =>
          ⟨h,fun E e => Classical.byContradiction fun ne => found ⟨g,h,E,e,ne⟩⟩)
      refine ⟨∅,by simp,?_,by simp [same]⟩
      rw [same]
      exact le_antisymm (fun _ h => h.1) (fun _ h => ⟨h,by simp⟩)

/-- At most log₂ of the visible index many reference poses suffice. -/
theorem joint_budget (K : Subgroup (Perm I)) (X : Set (Table I)) :
    ∃ P : Finset (Table I), (↑P : Set (Table I)) ⊆ X ∧ blind K ↑P = blind K X ∧
      2 ^ P.card * Nat.card (blind K X) ≤ Nat.card K :=
  budget_aux X (Nat.card K) K le_rfl

variable {bond : I → I → Prop} {p : I → V}

/-- A single choice of probes, independent of the hidden marking,
recovers all the identifiable stabilizers from finite, valid tests. -/
theorem joint_budget_solves (w : Window bond p X) (id : JointIdentifies bond p X) :
    ∃ P : Finset (Table I), (↑P : Set (Table I)) ⊆ X ∧
      2 ^ P.card ≤ Nat.card (candidates bond p) ∧
      (∀ a ∈ candidates bond p, (test (table p) P a).Finite ∧
        test (table p) P a ⊆ X ×ˢ X) ∧
      ∀ m, Marks bond m → solve (candidates bond p) (table p) P (common m) =
        (stabilizer m (table p) : Set (Perm I)) := by
  obtain ⟨P,sub,eq,bound⟩ := joint_budget (candidates bond p) X
  have panel : Panel (↑P : Set (Table I)) P :=
    ⟨Subset.rfl,fun E h => ⟨E,h,Subset.rfl⟩⟩
  have bot := separates_iff.mp ((joint_criterion w).mp id)
  refine ⟨P,sub,(Nat.le_mul_of_pos_right _ Nat.card_pos).trans bound,?_,?_⟩
  · intro a ha
    refine ⟨(P.finite_toSet.image _).insert _,?_⟩
    rintro _ (rfl|⟨E,e,rfl⟩)
    · exact ⟨w.base,w.base⟩
    exact ⟨sub e,w.copies a ha E (sub e)⟩
  intro m hm
  exact solve_exact panel hm (by rw [eq,bot]; exact bot_le)

assert_kernel_only joint_budget
assert_kernel_only joint_budget_solves

end TetraStereo.Combinatorics.RingBoundary.Network

import TetraStereo.Combinatorics.UniversalRingNetworkSensorDesign

/-!
# The first disagreement forces all binary patterns

For a restricted family of possible groups, counting positive tests up to
the shattering dimension suffices. In particular, k-way data can first
distinguish two populations only if they differ at 2^k or more groups.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open scoped Classical

variable {M R : Type} [Group M] [Fintype (Subgroup M)] [AddCancelCommMonoid R]
  {f g : Subgroup M → R} {S : Finset M}

def realizes (H : Subgroup M) (U N : Finset M) :=
  (U : Set M) ⊆ (H : Set M) ∧ Disjoint (N : Set M) (H : Set M)

def shattered (F : Finset (Subgroup M)) (S : Finset M) :=
  ∀ U ⊆ S, ∃ H ∈ F, realizes H U (S \ U)

theorem smaller (h : ∀ T : Finset M, T ⊂ S → counts id f T = counts id g T)
    (U N : Finset M) (sub : U ∪ N ⊂ S) :
    amount id f U N = amount id g U N := by
  induction N using Finset.induction_on generalizing U with
  | empty =>
    rw [amount_empty,amount_empty]
    exact h _ (by simpa using sub)
  | @insert x N _ ih =>
    have le : U ∪ N ⊆ U ∪ insert x N :=
      Finset.union_subset_union (Finset.Subset.refl U) (Finset.subset_insert x N)
    have eq : insert x U ∪ N = U ∪ insert x N := by ext; simp
    refine add_right_cancel (b := amount id f (insert x U) N) ?_
    rw [amount_split,ih U ⟨Finset.Subset.trans le sub.1,fun z => sub.2 (Finset.Subset.trans z le)⟩,ih (insert x U) (eq ▸ sub),amount_split]

theorem all_patterns (h : ∀ T : Finset M, T ⊂ S → counts id f T = counts id g T)
    (diff : counts id f S ≠ counts id g S)
    (U N : Finset M) (union : U ∪ N = S) (away : Disjoint U N) :
    amount id f U N ≠ amount id g U N := by
  induction N using Finset.induction_on generalizing U with
  | empty =>
    rw [Finset.union_empty] at union
    rwa [amount_empty,amount_empty,union]
  | @insert x N fresh ih =>
    have hx : x ∉ U := fun t => Finset.disjoint_left.mp away t (by simp)
    have ux : x ∈ S := by rw [← union];simp
    have eq : insert x U ∪ N = S := by rw [← union]; ext; simp
    have ne : Disjoint (insert x U) N := by
      rw [Finset.disjoint_insert_left]
      exact ⟨fresh,Finset.disjoint_left.mpr fun i a b =>
        Finset.disjoint_left.mp away a (Finset.mem_insert_of_mem b)⟩
    have sub : U ∪ N ⊂ S := by
      refine ⟨?_,fun t => ?_⟩
      · rw [← union]
        exact Finset.union_subset_union (Finset.Subset.refl U) (Finset.subset_insert x N)
      have z := t ux
      simp [hx,fresh] at z
    intro same
    apply ih (insert x U) eq ne
    refine add_left_cancel (a := amount id f U (insert x N)) ?_
    rw [amount_split,same,amount_split,smaller h U N sub]

theorem first_shatters (h : ∀ T : Finset M, T ⊂ S → counts id f T = counts id g T)
    (diff : counts id f S ≠ counts id g S) (F : Finset (Subgroup M))
    (supp : ∀ H, f H ≠ g H → H ∈ F) : shattered F S := by
  intro U sub
  have e : U ∪ (S \ U) = S := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    have a := @sub x
    tauto
  by_contra bad
  apply all_patterns h diff U (S \ U) e (Finset.disjoint_sdiff)
  apply Finset.sum_congr rfl
  intro H _
  by_cases m : realizes H U (S \ U)
  · have t : f H = g H := Classical.byContradiction fun n => bad ⟨H,supp H n,m⟩
    rw [t]
  unfold realizes at m
  simp only [id_eq,if_neg m]

omit [Fintype (Subgroup M)] in
theorem patterns_bound {F : Finset (Subgroup M)} (h : shattered F S) :
    2 ^ S.card ≤ F.card := by
  let trace (H : Subgroup M) := S.filter (fun x => x ∈ H)
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_surjOn trace
  intro U sub
  have us : U ⊆ S := Finset.mem_powerset.mp sub
  obtain ⟨H,a,pos,neg⟩ := h U us
  refine ⟨H,a,?_⟩
  ext x
  unfold trace
  rw [Finset.mem_filter]
  exact ⟨fun w => Classical.byContradiction fun n =>
    Set.disjoint_left.mp neg (Finset.mem_sdiff.mpr ⟨w.1,n⟩) w.2,fun u => ⟨us u,pos u⟩⟩

theorem least_difference [Fintype M] (diff : f ≠ g) :
    ∃ S : Finset M, counts id f S ≠ counts id g S ∧
      ∀ T : Finset M, T ⊂ S → counts id f T = counts id g T := by
  have e : ∃ U, counts id f U ≠ counts id g U := by
    by_contra! same
    apply diff
    funext H
    have a := recover_populations (K := id) (L := id) (w := f) (v := g)
      (log_cover M) (fun U _ => same U) H
    simpa [population] using a
  let bad : Finset (Finset M) := Finset.univ.filter fun U => counts id f U ≠ counts id g U
  obtain ⟨U,u⟩ := e
  obtain ⟨S,m,least⟩ := Finset.exists_min_image bad Finset.card
    ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩⟩
  refine ⟨S,(Finset.mem_filter.mp m).2, fun T t => ?_⟩
  by_contra ne
  exact (Finset.card_lt_card t).not_ge (least T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))

/-- A small physically attainable family caps the required coincidence order,
even if the full graph group is large. Zero weights are permitted. -/
theorem thin_recovery [Fintype M] {F : Finset (Subgroup M)} {d : ℕ}
    (supp : ∀ H, f H ≠ g H → H ∈ F)
    (thin : ∀ S : Finset M, shattered F S → S.card ≤ d)
    (h : ∀ U : Finset M, U.card ≤ d → counts id f U = counts id g U) : f = g := by
  by_contra ne
  obtain ⟨S,b,a⟩ := least_difference ne
  exact b (h S (thin S (first_shatters a b F supp)))

theorem sparse_recovery [Fintype M] {F : Finset (Subgroup M)} {d : ℕ}
    (supp : ∀ H, f H ≠ g H → H ∈ F) (small : F.card < 2 ^ (d+1))
    (h : ∀ U : Finset M, U.card ≤ d → counts id f U = counts id g U) : f = g := by
  apply thin_recovery supp _ h
  intro S a
  by_contra! lt
  exact small.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) lt).trans (patterns_bound a))

assert_kernel_only patterns_bound
assert_kernel_only least_difference
assert_kernel_only thin_recovery
assert_kernel_only sparse_recovery
assert_kernel_only smaller
assert_kernel_only all_patterns
assert_kernel_only first_shatters
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint

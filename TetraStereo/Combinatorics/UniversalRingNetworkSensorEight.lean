import TetraStereo.Combinatorics.UniversalRingNetworkSensorEightPanel

/-!
# Incompatible losses on the same fixed-length network

The two flips persist in one and the same contact observation near
the base. Each can individually be broken geometrically. No legal
nearby placement can break both, and two distinct minimal primes
force opposite swaps.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorEight
open HexagonStrip Filter Topology Set Equiv Recover Flex Sensor Eight Eight.Site
noncomputable section

def swaps : Set (Perm Site) := {A,B}

theorem retained_swaps {q : Site → V} (w : W q) :
    swaps ⊆ support Bond ∩ observed read q := by
  rw [panel_group w]
  rintro g (rfl|m)
  · exact (all_candidates _).mpr (.inr (.inl rfl))
  rw [mem_singleton_iff] at m
  exact (all_candidates _).mpr (.inr (.inr (.inl m)))

theorem germ_family : ∀ᶠ E in L, E ∈ family Bond (table base) := by
  rw [L,germ,eventually_map,eventually_inf_principal]
  have c : ∀ᶠ q in 𝓝 base, table q ∈ cell (table base) :=
    (continuous_table.tendsto base).eventually ((cell_open _).eventually_mem (center _))
  filter_upwards [c] with q cq h
  exact ⟨cq,⟨q,h.1.2.1,rfl⟩,h.1.1⟩

theorem cut_unavoidable : ∀ᶠ E in L, Preserved E A ∨ Preserved E B :=
  germ_family.mono fun _ e => unavoidable e

theorem individually (g : Perm Site) (m : g ∈ swaps) :
    ∃ᶠ q in 𝓝 base, (legal Bond base (fun _ => True) q ∧ W q) ∧
      Embedded q ∧ ¬ Preserved (table q) g := by
  rcases m with rfl|m
  · apply (move_u.and_eventually (stable.and embedded_near)).mono
    rintro q ⟨⟨locked,ne⟩,w,e⟩
    exact ⟨⟨⟨locked,e.1,trivial⟩,w⟩,e,fun h => ne (h u a).symm⟩
  rw [mem_singleton_iff] at m
  subst g
  apply (move_v.and_eventually (stable.and embedded_near)).mono
  rintro q ⟨⟨locked,ne⟩,w,e⟩
  exact ⟨⟨⟨locked,e.1,trivial⟩,w⟩,e,fun h => ne (h v c).symm⟩

theorem distinct_losses (g : Perm Site) (m : g ∈ swaps) :
    ∃ᶠ E in L, ¬ Preserved E g :=
  (in_germ _).mpr ((individually g m).mono fun _ h => ⟨h.1,h.2.2⟩)

theorem not_together : ¬ ∃ᶠ E in L, ∀ g ∈ swaps, ¬ Preserved E g := by
  intro all
  obtain ⟨_,e,t⟩ := (all.and_eventually cut_unavoidable).exists
  exact t.elim (e A (mem_insert _ _)) (e B (mem_insert_of_mem _ (mem_singleton _)))

theorem nonprime : ¬ (identities L).IsPrime :=
  fun h => not_together ((one_component h swaps).mpr distinct_losses)

theorem zero_divisors :
    defect A * defect B ∈ identities L ∧
      defect A ∉ identities L ∧ defect B ∉ identities L := by
  have single (g) (m : g ∈ swaps) : defect g ∉ identities L := by
    intro z
    exact (distinct_losses _ m)
      ((mem_id.mp z).mono fun _ e n => n ((defect_zero _ _).mp e))
  refine ⟨mem_id.mpr ?_,single _ (mem_insert _ _),
    single _ (mem_insert_of_mem _ (mem_singleton _))⟩
  exact cut_unavoidable.mono fun E e => by rw [map_mul,mul_eq_zero,defect_zero,defect_zero]; exact e

/-- Two different minimal primes of the actual local identities
remain necessary even after conditioning on the entire contact panel. -/
theorem two_components :
    ∃ P ∈ (identities L).minimalPrimes, ∃ Q ∈ (identities L).minimalPrimes,
      P ≠ Q ∧ swaps ∩ forced P = {A} ∧ swaps ∩ forced Q = {B} := by
  have keep (g) (m : g ∈ swaps) : ∃ᶠ E in L, ∀ k ∈ swaps \ {g}, ¬ Preserved E k := by
    rcases m with rfl|m
    · apply (distinct_losses B (mem_insert_of_mem _ (mem_singleton _))).mono
      rintro E b k ⟨t,n⟩
      exact (show k = B from t.resolve_left n).symm ▸ b
    rw [mem_singleton_iff] at m
    subst g
    apply (distinct_losses A (mem_insert _ _)).mono
    rintro E a k ⟨t,n⟩
    exact (t.resolve_right n).symm ▸ a
  obtain ⟨f,inj,acts⟩ := private_components swaps not_together keep
  let i : swaps := ⟨A,mem_insert _ _⟩
  let j : swaps := ⟨B,mem_insert_of_mem _ (mem_singleton _)⟩
  refine ⟨_,(f i).property,_,(f j).property,?_,acts i,acts j⟩
  intro bad
  have t : A = B := congrArg Subtype.val (inj (Subtype.ext bad))
  exact absurd (Equiv.congr_fun t a) (by decide)

assert_kernel_only retained_swaps
assert_kernel_only germ_family
assert_kernel_only cut_unavoidable
assert_kernel_only individually
assert_kernel_only distinct_losses
assert_kernel_only not_together
assert_kernel_only nonprime
assert_kernel_only zero_divisors
assert_kernel_only two_components

end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorEight


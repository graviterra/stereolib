import TetraStereo.Combinatorics.UniversalRingNetworkSensorPrime

/-!
# The unavoidable symmetries on one algebraic component

At each minimal prime of the real vanishing ideal we need only linear
coordinate differences. The resulting permutation mask is attained.
Every recurrent symmetry mask contains at least one such mask.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open MvPolynomial

abbrev Polys (I : Type) := MvPolynomial (I × I) ℝ

variable {I : Type} {L : Filter (Table I)} {P : Ideal (Polys I)}

def gap (g : Perm I) (i j : I) : Polys I := X (g i,g j) - X (i,j)

theorem gap_zero (E : Table I) (g : Perm I) (i j : I) :
    eval E (gap g i j) = 0 ↔ E (g i,g j) = E (i,j) := by
  simp [gap,sub_eq_zero]

def forced (P : Ideal (Polys I)) : Set (Perm I) := {g | ∀ i j, gap g i j ∈ P}

theorem forced_mono {Q : Ideal (Polys I)} (h : P ≤ Q) : forced P ⊆ forced Q :=
  fun _ e i j => h (e i j)

variable [Finite I]

theorem forced_id (L : Filter (Table I)) (g : Perm I) :
    g ∈ forced (identities L) ↔ ∀ᶠ E in L, Preserved E g := by
  simp only [forced,mem_setOf_eq,mem_id,Preserved,eventually_all,gap_zero]

theorem attain (p : P ∈ (identities L).minimalPrimes) :
    ∃ᶠ E in L, mask E = forced P := by
  classical
  have t := simultaneous p (fun x : Perm I × I × I => gap x.1 x.2.1 x.2.2)
  refine t.mono fun E h => ?_
  ext g
  change (∀ i j, E (g i,g j) = E (i,j)) ↔ ∀ i j, gap g i j ∈ P
  exact forall_congr' fun i => forall_congr' fun j =>
    (gap_zero E g i j).symm.trans (h (g,i,j))

/-- Simultaneous geometric loss, for any specified collection B of
permutations that must be broken. Finiteness comes from the site type. -/
theorem criterion (L : Filter (Table I)) (B : Set (Perm I)) :
    (∃ᶠ E in L, ∀ g ∈ B, ¬ Preserved E g) ↔
      ∃ P ∈ (identities L).minimalPrimes, Disjoint B (forced P) := by
  constructor
  · intro h
    have ev := frequently_iff_neBot.mp h
    obtain ⟨U,u⟩ := Filter.exists_ultrafilter_iff.mpr ev
    have down := le_inf_iff.mp u
    haveI : (identities (U : Filter (Table I))).IsPrime := ultra_prime U
    obtain ⟨P,p,le⟩ := Ideal.exists_minimalPrimes_le (refine_id down.1)
    refine ⟨P,p,Set.disjoint_left.mpr fun g a b => ?_⟩
    have ok := (forced_id _ g).mp (forced_mono le b)
    have forbid : ∀ᶠ E in U, ∀ g ∈ B, ¬ Preserved E g := le_principal_iff.mp down.2
    obtain ⟨E,w,v⟩ := (ok.and forbid).exists
    exact v g a w
  rintro ⟨P,p,d⟩
  apply (attain p).mono
  intro E e g a v
  exact Set.disjoint_left.mp d a (e ▸ (show g ∈ mask E from v))

theorem below {S : Set (Perm I)} (h : ∃ᶠ E in L, mask E = S) :
    ∃ P ∈ (identities L).minimalPrimes, forced P ⊆ S := by
  have b : ∃ᶠ E in L, ∀ g ∈ Sᶜ, ¬ Preserved E g :=
    h.mono fun E e g u a => u (e ▸ (show g ∈ mask E from a))
  obtain ⟨P,p,d⟩ := (criterion _ _).mp b
  exact ⟨P,p,fun _ a => Classical.byContradiction fun n => Set.disjoint_left.mp d n a⟩

theorem loss_iff (L : Filter (Table I)) :
    (∃ᶠ E in L, free E) ↔
      ∃ P ∈ (identities L).minimalPrimes, ∀ g ∈ forced P, g = 1 := by
  have eq (E : Table I) : free E ↔ ∀ g ∈ ({1} : Set (Perm I))ᶜ, ¬ Preserved E g :=
    ⟨fun h g a b => a (h g b),fun h g a => Classical.byContradiction fun b => h g b a⟩
  constructor
  · intro h
    obtain ⟨P,p,d⟩ := (criterion L ({1} : Set (Perm I))ᶜ).mp
      (h.mono fun E a => (eq E).mp a)
    exact ⟨P,p,fun _ a => Classical.byContradiction fun n => Set.disjoint_left.mp d n a⟩
  rintro ⟨P,p,u⟩
  exact (attain p).mono fun E e g a => u g (e ▸ (show g ∈ mask E from a))

assert_kernel_only gap_zero
assert_kernel_only forced_mono
assert_kernel_only forced_id
assert_kernel_only attain
assert_kernel_only criterion
assert_kernel_only below
assert_kernel_only loss_iff
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor

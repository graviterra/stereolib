import TetraStereo.Combinatorics.UniversalRingNetworkSensorDesign
import Mathlib.Data.ZMod.Basic

/-!
# A three-record ambiguity on the Klein four group

One ensemble has each order-two subgroup once. The other has the
trivial subgroup twice and the whole group once. Every single flag
has the same count, but two distinct nonidentity flags distinguish them.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint.Klein

abbrev K := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

def turn : Fin 3 → K :=
  ![(Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd 1),
    (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)]

theorem order : Nat.card K = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem involutions : ∀ i, turn i ≠ 1 ∧ turn i * turn i = 1 := by decide

theorem all_elements : ∀ g : K, g = 1 ∨ ∃ i, g = turn i := by decide

theorem distinct : ∀ i j, turn i = turn j ↔ i = j := by decide

def lines (i : Fin 3) : Subgroup K where
  carrier := {1, turn i}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl|rfl) (rfl|rfl) <;> simp [(involutions i).2]
  inv_mem' := by
    rintro a (rfl|rfl)
    · simp
    exact Or.inr (inv_eq_of_mul_eq_one_right (involutions i).2)

theorem size (i : Fin 3) : Nat.card (lines i) = 2 :=
  Set.ncard_pair (involutions i).1.symm

theorem incidence (i j : Fin 3) : turn i ∈ lines j ↔ i = j := by
  change turn i = 1 ∨ turn i = turn j ↔ _
  rw [or_iff_right (involutions i).1, distinct]

theorem different : Function.Injective lines := by
  intro i j h
  exact (incidence i j).mp (h ▸ (incidence i i).mpr rfl)

def mixture (i : Fin 3) : Subgroup K := if i = 0 then ⊤ else ⊥

def unitWeight (_ : Fin 3) : ℕ := 1

theorem mass :
    counts lines unitWeight ∅ = 3 ∧ counts mixture unitWeight ∅ = 3 := by
  simp [counts, unitWeight]

theorem mixed_count {U : Finset K} {g : K} (hg : g ∈ U) (ne : g ≠ 1) :
    counts mixture unitWeight U = 1 := by
  have h (i : Fin 3) : (U : Set K) ⊆ (mixture i : Set K) ↔ i = 0 := by
    constructor
    · intro inc
      by_contra notzero
      have v : g ∈ mixture i := inc hg
      rw [mixture, if_neg notzero, Subgroup.mem_bot] at v
      exact ne v
    · rintro rfl
      exact fun _ _ => Subgroup.mem_top _
  simp [counts, h, unitWeight]

theorem single_nonidentity (i : Fin 3) :
    counts lines unitWeight {turn i} = 1 ∧ counts mixture unitWeight {turn i} = 1 := by
  constructor
  · simp [counts, unitWeight, incidence]
  · exact mixed_count (by simp) (involutions i).1

theorem singles (g : K) :
    counts lines unitWeight {g} = counts mixture unitWeight {g} := by
  rcases all_elements g with rfl|⟨i,rfl⟩
  · simp [counts]
  exact (single_nonidentity i).1.trans (single_nonidentity i).2.symm

theorem order_one (U : Finset K) (small : U.card ≤ 1) :
    counts lines unitWeight U = counts mixture unitWeight U := by
  rcases (show U.card = 0 ∨ U.card = 1 by omega) with e|e
  · rw [Finset.card_eq_zero.mp e, mass.1, mass.2]
  obtain ⟨g,rfl⟩ := Finset.card_eq_one.mp e
  exact singles g

theorem full_population :
    population lines unitWeight ⊤ = 0 ∧ population mixture unitWeight ⊤ = 1 := by
  have h (i : Fin 3) : lines i ≠ ⊤ := by
    intro e
    have s := size i
    rw [e,Subgroup.card_top,order] at s
    contradiction
  simp [population, unitWeight, mixture, h]

theorem double (i j : Fin 3) (ne : i ≠ j) :
    counts lines unitWeight {turn i,turn j} = 0 ∧
    counts mixture unitWeight {turn i,turn j} = 1 := by
  constructor
  · apply Finset.sum_eq_zero
    intro k _
    apply if_neg
    intro h
    exact ne (((incidence i k).mp (h (by simp))).trans ((incidence j k).mp (h (by simp))).symm)
  · exact mixed_count (by simp) (involutions i).1

/-- Order two is necessary even for three records, and sufficient for
arbitrary finite populations on this group. -/
theorem minimum (d : ℕ) : generatedWithin K d ↔ 2 ≤ d := by
  constructor
  · intro h
    by_contra! small
    have eq := recover_populations (K := lines) (L := mixture)
      (w := unitWeight) (v := unitWeight) h (fun U u => order_one U (by omega)) ⊤
    rw [full_population.1, full_population.2] at eq
    contradiction
  intro h H
  obtain ⟨S,b,e⟩ := log_cover K H
  rw [order] at b
  exact ⟨S, b.trans h, e⟩

assert_kernel_only order
assert_kernel_only involutions
assert_kernel_only all_elements
assert_kernel_only distinct
assert_kernel_only size
assert_kernel_only incidence
assert_kernel_only different
assert_kernel_only mass
assert_kernel_only mixed_count
assert_kernel_only single_nonidentity
assert_kernel_only singles
assert_kernel_only order_one
assert_kernel_only full_population
assert_kernel_only double
assert_kernel_only minimum

end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint.Klein

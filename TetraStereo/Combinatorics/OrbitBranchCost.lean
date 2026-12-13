import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TetraStereo.KernelOnly

/-! # The cost of increasing the prime part of an orbit size

In an equitable partition all vertices of a cell have the same number of
neighbours in each other cell and in their own cell. Double counting edges
between cells constrains the p-adic valuations of their sizes. When every
degree is below twice the prime, the first rise past each positive level
requires a whole cell of vertices of degree strictly larger than the prime.

This argument counts actual vertices. It applies to orbit partitions even
if the group acts nonfaithfully or the action on selected sites has a kernel.
-/

namespace TetraStereo.Combinatorics.OrbitBranchCost

open Finset

variable {V : Type*} [Fintype V] (adj : V → V → Prop) [DecidableRel adj]

/-- Number of distinct neighbours in the ambient finite graph. -/
def degree (x : V) : ℕ := (univ.filter (adj x)).card

/-- A partition supplied by giving the cell containing each vertex. -/
structure Equitable (cell : V → Finset V) : Prop where
  mem : ∀ x, x ∈ cell x
  same : ∀ x z, z ∈ cell x → cell z = cell x
  uniform : ∀ x y z, z ∈ cell x →
    ((cell y).filter (adj z)).card = ((cell y).filter (adj x)).card

/-- The exponent of the prime in the cardinality of the cell. -/
def level (p : ℕ) (cell : V → Finset V) (x : V) : ℕ := padicValNat p (cell x).card

variable {adj} {cell : V → Finset V} {p : ℕ} [hp : Fact p.Prime]

/-- Across an ascending edge the valuation rises by one and the source
vertex has exactly p neighbours in the destination cell. -/
theorem rise (E : Equitable adj cell) (symm : ∀ x y, adj x y → adj y x)
    (cap : ∀ x, degree adj x < 2 * p) {x y : V}
    (edge : adj x y) (up : level p cell x < level p cell y) :
    level p cell y = level p cell x + 1 ∧ ((cell y).filter (adj x)).card = p := by
  have balance : (cell x).card * ((cell y).filter (adj x)).card =
      (cell y).card * ((cell x).filter (adj y)).card := by
    refine card_mul_eq_card_mul adj (E.uniform x y) ?_
    intro z hz
    refine Eq.trans (congrArg Finset.card ?_) (E.uniform y x z hz)
    ext w
    simp only [mem_bipartiteBelow, mem_filter]
    exact and_congr_right fun _ => ⟨symm w z, symm z w⟩
  have a := (card_pos.mpr ⟨y, mem_filter.mpr ⟨E.mem y, edge⟩⟩ :
      0 < ((cell y).filter (adj x)).card).ne'
  have b := (card_pos.mpr ⟨x, mem_filter.mpr ⟨E.mem x, symm x y edge⟩⟩ :
      0 < ((cell x).filter (adj y)).card).ne'
  have eq := congrArg (padicValNat p) balance
  rw [padicValNat.mul (card_pos.mpr ⟨x, E.mem x⟩).ne' a,
    padicValNat.mul (card_pos.mpr ⟨y, E.mem y⟩).ne' b] at eq
  unfold level at *
  have count : ((cell y).filter (adj x)).card = p := by
    refine Nat.eq_of_dvd_of_lt_two_mul a (dvd_of_one_le_padicValNat (by omega)) ?_
    exact lt_of_le_of_lt (card_le_card (filter_subset_filter _ (subset_univ _))) (cap x)
  rw [count, padicValNat_self] at eq
  exact ⟨by omega, count⟩

/-- Find the first edge over a positive threshold. There is an earlier
neighbour at or below the threshold, even if the walk revisits cells. -/
private theorem first_crossing (f : ℕ → ℕ) {j n : ℕ} (start : f 0 = 0)
    (step : ∀ i < n, f (i + 1) ≤ f i + 1) (hj : 0 < j) (finish : j < f n) :
    ∃ i, i + 2 ≤ n ∧ f i ≤ j ∧ f (i + 1) = j ∧ j < f (i + 2) := by
  have ex : ∃ k, j < f k := ⟨n, finish⟩
  have h := Nat.find_spec ex
  have hn := Nat.find_min' ex finish
  have low : ∀ k < Nat.find ex, f k ≤ j := fun _ hk => not_lt.mp (Nat.find_min ex hk)
  generalize Nat.find ex = k at h hn low
  rcases k with _ | _ | i
  · omega
  · have := step 0 (by omega)
    omega
  · have := low (i + 1) (by omega)
    have := step (i + 1) (by omega)
    exact ⟨i, hn, low i (by omega), by omega, h⟩

/-- Every intermediate positive level contributes a cell of high-degree
vertices. The walk only uses its entries from 0 to n inclusive. -/
theorem costly_cell (E : Equitable adj cell) (symm : ∀ x y, adj x y → adj y x)
    (cap : ∀ x, degree adj x < 2 * p) (w : ℕ → V) {n j : ℕ}
    (walk : ∀ i < n, adj (w i) (w (i + 1))) (start : level p cell (w 0) = 0)
    (hj : 0 < j) (finish : j < level p cell (w n)) :
    ∃ x, level p cell x = j ∧ ∀ z ∈ cell x, p < degree adj z := by
  have step (i) (hi : i < n) : level p cell (w (i + 1)) ≤ level p cell (w i) + 1 := by
    by_cases up : level p cell (w i) < level p cell (w (i + 1))
    · exact (rise E symm cap (walk i hi) up).1.le
    · omega
  obtain ⟨i, hi, lo, mid, high⟩ :=
    first_crossing (fun k => level p cell (w k)) start step hj finish
  have count := (rise E symm cap (walk (i + 1) (by omega)) (mid.trans_lt high)).2
  refine ⟨w (i + 1), mid, ?_⟩
  intro z hz
  have pos : 0 < ((cell (w i)).filter (adj z)).card := by
    rw [E.uniform _ _ _ hz]
    exact card_pos.mpr ⟨w i, mem_filter.mpr ⟨E.mem _, symm _ _ (walk i (by omega))⟩⟩
  obtain ⟨u, hu⟩ := card_pos.mp pos
  obtain ⟨hu, zu⟩ := mem_filter.mp hu
  rw [← count, ← E.uniform _ _ _ hz]
  refine card_lt_card ⟨filter_subset_filter _ (subset_univ _), ?_⟩
  intro sub
  have hu' := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ u, zu⟩))).1
  have same := (E.same _ _ hu).symm.trans (E.same _ _ hu')
  unfold level at lo high
  rw [same] at lo
  exact (not_lt.mpr lo) high

private theorem geometric_cost (r : ℕ) :
    (p ^ r - p) / (p - 1) = ∑ j ∈ (range r).erase 0, p ^ j := by
  have hp' := hp.out.two_le
  by_cases hr : r = 0
  · subst r
    simp [Nat.sub_eq_zero_of_le (show 1 ≤ p by omega)]
  have geom := geom_sum_mul_add (p - 1) r
  simp only [Nat.sub_add_cancel (show 1 ≤ p by omega)] at geom
  rw [← sum_erase_add _ _ (mem_range.mpr (Nat.pos_of_ne_zero hr)), pow_zero,
    add_mul, one_mul] at geom
  apply Nat.div_eq_of_eq_mul_left (by omega)
  omega

/-- Vertices with more than p neighbours. -/
def expensive (adj : V → V → Prop) [DecidableRel adj] (p : ℕ) : Finset V :=
  univ.filter fun x => p < degree adj x

/-- At equality all expensive vertices lie at the intermediate levels.
At each such level they constitute a single cell of the smallest possible size. -/
def Tight (adj : V → V → Prop) [DecidableRel adj] (cell : V → Finset V) (p r : ℕ) : Prop :=
  (∀ x ∈ expensive adj p, 0 < level p cell x ∧ level p cell x < r) ∧
  ∀ j, 0 < j → j < r → ∃ x, (cell x).card = p ^ j ∧
    cell x = (expensive adj p).filter fun z => level p cell z = j

/-- Lower bound from a walk between a cell of size coprime to p and
one of size divisible by p^r. The cell sizes need not be prime powers.
Equality determines the expensive cells. -/
theorem equitable_cost (E : Equitable adj cell) (symm : ∀ x y, adj x y → adj y x)
    (cap : ∀ x, degree adj x < 2 * p) (w : ℕ → V) {n r : ℕ}
    (walk : ∀ i < n, adj (w i) (w (i + 1)))
    (start : ¬p ∣ (cell (w 0)).card) (finish : p ^ r ∣ (cell (w n)).card) :
    (p ^ r - p) / (p - 1) ≤ (expensive adj p).card ∧
    ((p ^ r - p) / (p - 1) = (expensive adj p).card → Tight adj cell p r) := by
  have zero : level p cell (w 0) = 0 := padicValNat.eq_zero_of_not_dvd start
  have last : r ≤ level p cell (w n) :=
    (padicValNat_dvd_iff_le (card_pos.mpr ⟨_, E.mem _⟩).ne').mp finish
  let levels := (range r).erase 0
  let costly := expensive adj p
  let layer (j : ℕ) := costly.filter fun x => level p cell x = j
  have charge (j : ℕ) (hj : j ∈ levels) :
      ∃ x, p ^ j ≤ (cell x).card ∧ cell x ⊆ layer j := by
    obtain ⟨ne, lt⟩ := mem_erase.mp hj
    obtain ⟨x, hx, big⟩ := costly_cell E symm cap w walk zero (Nat.pos_of_ne_zero ne)
      (lt_of_lt_of_le (mem_range.mp lt) last)
    have dvd : p ^ j ∣ (cell x).card := by rw [← hx]; exact pow_padicValNat_dvd
    refine ⟨x, Nat.le_of_dvd (card_pos.mpr ⟨_, E.mem x⟩) dvd, ?_⟩
    intro z hz
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, big z hz⟩, ?_⟩
    unfold level
    rw [E.same x z hz]
    exact hx
  have pointwise (j : ℕ) (hj : j ∈ levels) : p ^ j ≤ (layer j).card := by
    obtain ⟨_, lower, sub⟩ := charge j hj
    exact lower.trans (card_le_card sub)
  have total : ∑ j ∈ levels, (layer j).card =
      (costly.filter fun x => level p cell x ∈ levels).card :=
    sum_card_fiberwise_eq_card_filter costly levels (level p cell)
  have lower := sum_le_sum pointwise
  have upper := total.le.trans (card_filter_le _ _)
  rw [geometric_cost]
  refine ⟨lower.trans upper, fun eq => ?_⟩
  have exactSum := le_antisymm lower (upper.trans eq.ge)
  constructor
  · have all := eq_of_subset_of_card_le (filter_subset _ costly)
      (eq.ge.trans (exactSum.trans total).le)
    intro x hx
    have hx' := all.symm.subset hx
    obtain ⟨ne, lt⟩ := mem_erase.mp (mem_filter.mp hx').2
    exact ⟨Nat.pos_of_ne_zero ne, mem_range.mp lt⟩
  · intro j pos lt
    have hj : j ∈ levels := mem_erase.mpr ⟨pos.ne', mem_range.mpr lt⟩
    have size := (sum_eq_sum_iff_of_le pointwise).mp exactSum j hj
    obtain ⟨x, le, sub⟩ := charge j hj
    exact ⟨x, le_antisymm ((card_le_card sub).trans size.ge) le,
      eq_of_subset_of_card_le sub (size.ge.trans le)⟩

section Action

variable (G : Type*) [Group G] [Fintype G] [MulAction G V] [DecidableEq V]

/-- The distinct images of a vertex, counting repetitions just once. -/
def orbit (x : V) : Finset V := univ.image fun g : G => g • x

omit [Fintype V] in
/-- Automorphisms supply the uniformity needed in the edge count. -/
theorem orbit_equitable (pres : ∀ (g : G) x y, adj x y → adj (g • x) (g • y)) :
    Equitable adj (orbit G) := by
  have closed (g : G) {x z : V} (hz : z ∈ orbit G x) : g • z ∈ orbit G x := by
    obtain ⟨k, _, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨g * k, mem_univ _, mul_smul _ _ _⟩
  constructor
  · exact fun x => mem_image.mpr ⟨1, mem_univ _, one_smul G x⟩
  · intro x z hz
    obtain ⟨g, _, rfl⟩ := mem_image.mp hz
    ext u
    constructor
    · intro hu
      obtain ⟨k, _, rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨k * g, mem_univ _, mul_smul _ _ _⟩
    · intro hu
      obtain ⟨k, _, rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨k * g⁻¹, mem_univ _, by rw [mul_smul, inv_smul_smul]⟩
  · intro x y z hz
    obtain ⟨g, _, rfl⟩ := mem_image.mp hz
    symm
    refine card_bij' (fun u _ => g • u) (fun u _ => g⁻¹ • u) ?_ ?_
      (fun _ _ => inv_smul_smul _ _) (fun _ _ => smul_inv_smul _ _)
    · intro u hu
      obtain ⟨hu, edge⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨closed g hu, pres g _ _ edge⟩
    · intro u hu
      obtain ⟨hu, edge⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨closed g⁻¹ hu, by simpa using pres g⁻¹ _ _ edge⟩

/-- For a graph of maximum degree four, the cost in degree-four vertices of an orbit
divisible by 3^r reachable from a fixed point or any orbit prime to three. -/
theorem quaternary_cost (pres : ∀ (g : G) x y, adj x y → adj (g • x) (g • y))
    (symm : ∀ x y, adj x y → adj y x) (cap : ∀ x, degree adj x ≤ 4)
    (w : ℕ → V) {n r : ℕ} (walk : ∀ i < n, adj (w i) (w (i + 1)))
    (start : ¬3 ∣ (orbit G (w 0)).card) (finish : 3 ^ r ∣ (orbit G (w n)).card) :
    (3 ^ r - 3) / 2 ≤ (univ.filter fun x => degree adj x = 4).card := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have bound := equitable_cost (orbit_equitable G pres) symm
    (p := 3) (fun x => by have := cap x; omega) w walk start finish
  refine bound.1.trans (card_le_card ?_)
  intro x hx
  obtain ⟨mem, deg⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem, le_antisymm (cap x) deg⟩

end Action

assert_kernel_only TetraStereo.Combinatorics.OrbitBranchCost.rise
assert_kernel_only TetraStereo.Combinatorics.OrbitBranchCost.costly_cell
assert_kernel_only TetraStereo.Combinatorics.OrbitBranchCost.equitable_cost
assert_kernel_only TetraStereo.Combinatorics.OrbitBranchCost.orbit_equitable
assert_kernel_only TetraStereo.Combinatorics.OrbitBranchCost.quaternary_cost

end TetraStereo.Combinatorics.OrbitBranchCost

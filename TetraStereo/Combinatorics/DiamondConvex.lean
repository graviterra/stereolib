import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import TetraStereo.KernelOnly

/-! # Geodesic convexity in two consecutive layers of the integer lattice

With four coordinates this is the slab model of the diamond graph. For any
finite set of coordinates we prove that the ambient shortest walk length is
the sum of coordinate distances. The subsets closed under all shortest walks
are exactly the intersections of the slab with coordinate boxes. No separate
connectedness assumption or finiteness of the subset is needed.
-/

namespace TetraStereo.Combinatorics.DiamondConvex

variable {I : Type*} [Fintype I]

def Slab (x : I → ℤ) : Prop :=
  (∑ i, x i) = 0 ∨ (∑ i, x i) = 1

/-- One unit change in one coordinate, within the two layers. -/
def Edge (x y : I → ℤ) : Prop :=
  Slab x ∧ Slab y ∧ ∃ i, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j, j ≠ i → y j = x j

/-- Existence of an ambient walk with the specified number of edges. -/
inductive Walk : (I → ℤ) → (I → ℤ) → ℕ → Prop
  | nil {x} : Slab x → Walk x x 0
  | cons {x t y n} : Edge x t → Walk t y n → Walk x y (n + 1)

/-- Splitting a shortest walk at one of its vertices. -/
def OnShortest (x t y : I → ℤ) : Prop :=
  ∃ p q, Walk x t p ∧ Walk t y q ∧ ∀ n, Walk x y n → p + q ≤ n

def Between (x t y : I → ℤ) : Prop :=
  ∀ i, (x i ≤ t i ∧ t i ≤ y i) ∨ (y i ≤ t i ∧ t i ≤ x i)

def dist (x y : I → ℤ) : ℕ :=
  ∑ i, (x i - y i).natAbs

variable {x y t : I → ℤ} {n : ℕ}

theorem dist_triangle (x t y : I → ℤ) : dist x y ≤ dist x t + dist t y := by
  unfold dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by omega

theorem dist_add_iff : dist x y = dist x t + dist t y ↔ Between x t y := by
  unfold dist
  rw [← Finset.sum_add_distrib, Finset.sum_eq_sum_iff_of_le (fun i _ => by omega)]
  constructor
  · intro h i
    have := h i (Finset.mem_univ i)
    omega
  · intro h i _
    have := h i
    omega

theorem Edge.dist_eq_one (h : Edge x t) : dist x t = 1 := by
  obtain ⟨_, _, i, hi, hj⟩ := h
  unfold dist
  rw [Finset.sum_eq_single i]
  · omega
  · intro j _ hji
    rw [hj j hji]
    omega
  · simp

theorem Walk.lower_bound (h : Walk x y n) : dist x y ≤ n := by
  induction h with
  | nil => simp [dist]
  | @cons x t y k e _ ih =>
    have := dist_triangle x t y
    have := e.dist_eq_one
    omega

/-- Unless the endpoints agree, a nondecreasing total demands an increase
somewhere. This also covers displacement inside a single layer. -/
private theorem some_increase (hne : x ≠ y) (h : (∑ i, x i) ≤ ∑ i, y i) :
    ∃ i, x i < y i := by
  by_contra no
  have le : ∀ i ∈ Finset.univ, y i ≤ x i := fun i _ =>
    le_of_not_gt fun lt => no ⟨i, lt⟩
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp ((Finset.sum_le_sum le).antisymm h)
  exact hne (funext fun i => (eq i (Finset.mem_univ i)).symm)

/-- From layer zero take an increasing step. From layer one take a
decreasing step. The step never passes the target in that coordinate. -/
theorem toward (hx : Slab x) (hy : Slab y) (hne : x ≠ y) :
    ∃ t, Edge x t ∧ Between x t y := by
  classical
  have dir : ∃ (i : I) (k : ℤ), ((x i < y i ∧ k = 1) ∨ (y i < x i ∧ k = -1)) ∧
      ((∑ j, x j) + k = 0 ∨ (∑ j, x j) + k = 1) := by
    unfold Slab at hy
    rcases hx with h | h
    · obtain ⟨i, hi⟩ := some_increase hne (by omega)
      exact ⟨i, 1, Or.inl ⟨hi, rfl⟩, Or.inr (by omega)⟩
    · obtain ⟨i, hi⟩ := some_increase hne.symm (by omega)
      exact ⟨i, -1, Or.inr ⟨hi, rfl⟩, Or.inl (by omega)⟩
  obtain ⟨i, k, hk, hs⟩ := dir
  let t := fun j => x j + if j = i then k else 0
  have ht : Slab t := by
    simpa [Slab, t, Finset.sum_add_distrib] using hs
  have ti : t i = x i + k := by simp [t]
  have rest : ∀ j, j ≠ i → t j = x j := fun j h => by simp [t, h]
  refine ⟨t, ⟨hx, ht, i, by omega, rest⟩, ?_⟩
  intro j
  by_cases h : j = i
  · subst j
    omega
  · rw [rest j h]
    omega

theorem shortest {x : I → ℤ} (hx : Slab x) (hy : Slab y) : Walk x y (dist x y) := by
  by_cases h : x = y
  · subst y
    simpa [dist] using Walk.nil hx
  obtain ⟨t, e, ht⟩ := toward hx hy h
  have eq := dist_add_iff.mpr ht
  rw [e.dist_eq_one, Nat.add_comm] at eq
  rw [eq]
  exact Walk.cons e (shortest e.2.1 hy)
termination_by dist x y
decreasing_by
  have := e.dist_eq_one
  omega

theorem onShortest_iff (hx : Slab x) (ht : Slab t) (hy : Slab y) :
    OnShortest x t y ↔ Between x t y := by
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    exact dist_add_iff.mp ((dist_triangle x t y).antisymm
      ((Nat.add_le_add hp.lower_bound hq.lower_bound).trans (h _ (shortest hx hy))))
  · intro hb
    refine ⟨_, _, shortest hx ht, shortest ht hy, fun n w => ?_⟩
    rw [← dist_add_iff.mpr hb]
    exact w.lower_bound

/-- Closure under every shortest walk in the ambient graph. -/
def Convex (S : Set (I → ℤ)) : Prop :=
  ∀ ⦃x y t⦄, x ∈ S → y ∈ S → OnShortest x t y → t ∈ S

/-- Independent coordinate bounds, witnessed by possibly different points
for each bound and each coordinate. This allows unbounded sets as well. -/
def box (S : Set (I → ℤ)) : Set (I → ℤ) :=
  {z | Slab z ∧ ∀ i, (∃ a ∈ S, a i ≤ z i) ∧ (∃ b ∈ S, z i ≤ b i)}

variable {S : Set (I → ℤ)} {z : I → ℤ}

/-- One step towards the target also points towards a member of the set
that witnesses the corresponding bound. Repeat until the target is reached. -/
theorem Convex.mem_of_mem_box (hc : Convex S) (hs : ∀ a ∈ S, Slab a)
    (hz : z ∈ box S) {x : I → ℤ} (hx : x ∈ S) : z ∈ S := by
  by_cases h : x = z
  · exact h ▸ hx
  obtain ⟨t, e, hb⟩ := toward (hs x hx) hz.1 h
  obtain ⟨i, hi, rest⟩ := e.2.2
  have hit := hb i
  obtain ⟨⟨a, ha, la⟩, ⟨b, hb', ub⟩⟩ := hz.2 i
  have witness : ∃ y ∈ S, (x i ≤ t i ∧ t i ≤ y i) ∨ (y i ≤ t i ∧ t i ≤ x i) := by
    rcases hi with h | h
    · exact ⟨b, hb', Or.inl (by omega)⟩
    · exact ⟨a, ha, Or.inr (by omega)⟩
  obtain ⟨y, hy, hi'⟩ := witness
  have ht : t ∈ S := by
    refine hc hx hy ((onShortest_iff e.1 e.2.1 (hs y hy)).mpr ?_)
    intro j
    by_cases hj : j = i
    · exact hj.symm ▸ hi'
    · rw [rest j hj]
      omega
  have eq := dist_add_iff.mpr hb
  rw [e.dist_eq_one] at eq
  exact hc.mem_of_mem_box hs hz ht
termination_by dist x z
decreasing_by
  have := e.dist_eq_one
  omega

theorem box_convex (S : Set (I → ℤ)) : Convex (box S) := by
  intro x y t hx hy h
  have ht : Slab t := by
    obtain ⟨_, _, _, w, _⟩ := h
    cases w with
    | nil h => exact h
    | cons e _ => exact e.1
  refine ⟨ht, fun i => ?_⟩
  obtain ⟨⟨a, ha, la⟩, ⟨b, hb, ub⟩⟩ := hx.2 i
  obtain ⟨⟨c, hc, lc⟩, ⟨d, hd, ud⟩⟩ := hy.2 i
  rcases (onShortest_iff hx.1 ht hy.1).mp h i with ⟨l, u⟩ | ⟨l, u⟩
  · exact ⟨⟨a, ha, la.trans l⟩, ⟨d, hd, u.trans ud⟩⟩
  · exact ⟨⟨c, hc, lc.trans l⟩, ⟨b, hb, u.trans ub⟩⟩

theorem convex_iff_eq_box (hs : ∀ a ∈ S, Slab a) (hne : S.Nonempty) :
    Convex S ↔ S = box S := by
  constructor
  · intro hc
    obtain ⟨a, ha⟩ := hne
    exact Set.Subset.antisymm
      (fun z hz => ⟨hs z hz, fun _ => ⟨⟨z, hz, le_rfl⟩, ⟨z, hz, le_rfl⟩⟩⟩)
      (fun _ hz => hc.mem_of_mem_box hs hz ha)
  · intro e
    rw [e]
    exact box_convex S

assert_kernel_only TetraStereo.Combinatorics.DiamondConvex.Walk.lower_bound
assert_kernel_only TetraStereo.Combinatorics.DiamondConvex.shortest
assert_kernel_only TetraStereo.Combinatorics.DiamondConvex.onShortest_iff
assert_kernel_only TetraStereo.Combinatorics.DiamondConvex.box_convex
assert_kernel_only TetraStereo.Combinatorics.DiamondConvex.convex_iff_eq_box

end TetraStereo.Combinatorics.DiamondConvex

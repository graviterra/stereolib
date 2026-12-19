import TetraStereo.Combinatorics.UniversalRingNetworkSensorOrbit

/-!
# Exact exclusion of a false symmetry with a shared noisy readout

Given a family of thresholds, the adversary chooses one perturbed
value per sensor. All comparisons and all thresholds use these same
values. For a relation of required equalities, the adversary loses
exactly when a single threshold cleanly separates two indices in a
single connected component of this relation. For a permutation these
components are its cycles on sensors, possibly much longer than two.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorOrbit
open Equiv Set
noncomputable section

variable {J : Type} {E : J → ℝ} {R : J → J → Prop} {r : ℝ} {T : Set ℝ}

/-- A threshold which forces a disagreement independently of the errors. -/
def separates (R : J → J → Prop) (E : J → ℝ) (r : ℝ) : Set ℝ :=
  {t | ∃ x y, Relation.EqvGen R x y ∧ E x + r < t ∧ t ≤ E y - r}

def Consistent (R : J → J → Prop) (F : J → ℝ) (T : Set ℝ) :=
  ∀ t ∈ T, ∀ x y, R x y → (F x < t ↔ F y < t)

theorem clean_exclusion {t : ℝ} (a : t ∈ T) (h : t ∈ separates R E r)
    {F : J → ℝ} (ok : Within E F r) : ¬ Consistent R F T := by
  intro c
  obtain ⟨x,y,path,low,high⟩ := h
  have same : F x < t ↔ F y < t := by
    clear low high
    induction path with
    | rel i j e => exact c t a i j e
    | refl => rfl
    | symm _ _ _ v => exact v.symm
    | trans _ _ _ _ _ u v => exact u.trans v
  have v := same.mp (by linarith only [(abs_le.mp (ok x)).2,low])
  linarith only [v,high,(abs_le.mp (ok y)).1]

variable [Fintype J]

/-- No threshold separates a component. Pull all readings down toward
the largest lower error limit in their component, respecting the local
upper limit. The resulting single readout works for the entire family. -/
theorem clip (hr : 0 ≤ r) (h : Disjoint T (separates R E r)) :
    ∃ F, Within E F r ∧ Consistent R F T := by
  classical
  have largest (x : J) : ∃ y, Relation.EqvGen R x y ∧
      ∀ z, Relation.EqvGen R x z → E z ≤ E y := by
    let s := Finset.univ.filter (Relation.EqvGen R x)
    have ne : s.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl _⟩⟩
    obtain ⟨y,inS,m⟩ := s.exists_max_image E ne
    exact ⟨y,(Finset.mem_filter.mp inS).2,
      fun z a => m z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)⟩
  choose m hm top using largest
  let F := fun x => min (E x + r) (E (m x) - r)
  refine ⟨F,?_,?_⟩
  · intro x
    have u := top x x (.refl _)
    rw [abs_le]
    unfold F
    constructor
    · rw [le_sub_iff_add_le,le_min_iff]
      constructor <;> linarith
    linarith only [min_le_left (E x + r) (E (m x) - r)]
  intro t a x y e
  have v (z) : F z < t ↔ E (m z) - r < t := by
    unfold F
    rw [min_lt_iff]
    refine ⟨?_,Or.inr⟩
    rintro (lo|lo)
    · by_contra! no
      exact Set.disjoint_left.mp h a ⟨z,m z,hm z,lo,no⟩
    exact lo
  have path : Relation.EqvGen R x y := .rel _ _ e
  have eq : E (m x) = E (m y) := le_antisymm
    (top y (m x) (.trans _ _ _ (.symm _ _ path) (hm x)))
    (top x (m y) (.trans _ _ _ path (hm y)))
  rw [v x,v y,eq]

theorem exclusion_iff (hr : 0 ≤ r) :
    (∀ F, Within E F r → ¬ Consistent R F T) ↔
      ∃ t ∈ T, t ∈ separates R E r := by
  constructor
  · intro h
    by_contra! loss
    obtain ⟨F,ok,c⟩ := clip hr (Set.disjoint_left.mpr loss)
    exact h F ok c
  rintro ⟨_,a,cutoff⟩ _ ok
  exact clean_exclusion a cutoff ok

assert_kernel_only clean_exclusion
assert_kernel_only clip
assert_kernel_only exclusion_iff
end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorOrbit

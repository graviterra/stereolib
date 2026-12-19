import TetraStereo.Combinatorics.UniversalRingNetworkSensorOrbitExclude
import Mathlib.Data.Set.Card

/-!
# Complete synthesis of robust threshold families

Each candidate g requires equality on the sensor pairs described by R g.
For any prescribed set H of surviving candidates among K, realizability by
a family of cuts reduces to one interval hitting condition per outsider.
Even an infinite family can be replaced by a common canonical finite grid.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorOrbit
open Equiv Set
noncomputable section

variable {J A : Type} {E : J → ℝ} {R : A → J → J → Prop}
  {r : ℝ} {T : Set ℝ} {K H : Set A}

def combined (R : A → J → J → Prop) (H : Set A) (x y : J) :=
  ∃ g ∈ H, R g x y

def Design (K H : Set A) (R : A → J → J → Prop) (E : J → ℝ) (r : ℝ) (T : Set ℝ) :=
  ∀ F, Within E F r → ∀ g ∈ K, Consistent (R g) F T ↔ g ∈ H

/-- A list of at most one admissible threshold per sensor. -/
def grid (R : J → J → Prop) (E : J → ℝ) (r : ℝ) :=
  Set.range (fun i => E i - r) \ forbidden R E r

variable [Fintype J]

theorem design_iff (hr : 0 ≤ r) (sub : H ⊆ K) :
    Design K H R E r T ↔ Disjoint T (forbidden (combined R H) E r) ∧
      ∀ g ∈ K \ H, ∃ t ∈ T, t ∈ separates (R g) E r := by
  rw [← bank_iff hr]
  constructor
  · intro a
    constructor
    · rintro F u t h x y ⟨g,k,e⟩
      exact (a F u g (sub k)).mpr k t h x y e
    rintro g ⟨k,d⟩
    exact (exclusion_iff hr).mp (fun F u c => d ((a F u g k).mp c))
  rintro ⟨yes,no⟩ F u g k
  exact ⟨fun c => by
    by_contra n
    exact (exclusion_iff hr).mpr (no g ⟨k,n⟩) F u c,
    fun a t h x y e => yes F u t h x y ⟨g,a,e⟩⟩

theorem grid_size (P : J → J → Prop) (E : J → ℝ) (r : ℝ) :
    (grid P E r).Finite ∧ (grid P E r).ncard ≤ Fintype.card J := by
  have f := Set.finite_range (fun i => E i - r)
  refine ⟨f.subset Set.diff_subset,(Set.ncard_le_ncard Set.diff_subset f).trans ?_⟩
  rw [← Set.image_univ,← Nat.card_eq_fintype_card,← Set.ncard_univ]
  exact Set.ncard_image_le

/-- Round upward to the next lower endpoint. Protecting a desired
symmetry may exclude a whole interval whose right endpoint is unsafe,
but its left endpoint is safe with respect to that interval. -/
theorem round_all {P Q : J → J → Prop} {t : ℝ}
    (ok : t ∉ forbidden P E r) (h : t ∈ separates Q E r) :
    ∃ u ∈ grid P E r, ∀ Q', t ∈ separates Q' E r → u ∈ separates Q' E r := by
  classical
  obtain ⟨_,y,_,_,hi⟩ := h
  let s := Finset.univ.filter (fun i => t ≤ E i - r)
  have hy : y ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  obtain ⟨z,hz,least⟩ := s.exists_min_image E ⟨y,hy⟩
  have tz := (Finset.mem_filter.mp hz).2
  refine ⟨E z - r,⟨⟨z,rfl⟩,?_⟩,?_⟩
  swap
  · rintro _ ⟨i,j,p,a,b⟩
    have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩
    exact ⟨i,j,p,a.trans_le tz,sub_le_sub_right (least j hj) _⟩
  rintro ⟨i,j,q,ne,a,b⟩
  refine ok ⟨i,j,q,ne,?_,tz.trans b⟩
  by_contra! n
  have w (k : J) (v : min (E i) (E j) = E k) : False := by
    rw [v] at n a
    exact a.not_ge (sub_le_sub_right (least k (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,n⟩)) _)
  rcases le_total (E i) (E j) with e|e
  · exact w i (min_eq_left e)
  exact w j (min_eq_right e)

/-- A complete design test against all real threshold families, even
infinite ones. The same finite grid works for every excluded candidate. -/
theorem synthesis (hr : 0 ≤ r) (sub : H ⊆ K) :
    (∃ T, Design K H R E r T) ↔ Design K H R E r (grid (combined R H) E r) := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨T,u⟩
  obtain ⟨a,b⟩ := (design_iff hr sub).mp u
  refine (design_iff hr sub).mpr ⟨Set.disjoint_left.mpr (fun _ h => h.2),?_⟩
  intro g k
  obtain ⟨t,ht,m⟩ := b g k
  obtain ⟨u,s,c⟩ := round_all (Set.disjoint_left.mp a ht) m
  exact ⟨u,s,c _ m⟩

assert_kernel_only design_iff
assert_kernel_only grid_size
assert_kernel_only round_all
assert_kernel_only synthesis
end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorOrbit

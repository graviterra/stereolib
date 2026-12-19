import TetraStereo.Combinatorics.UniversalRingNetworkSensorOrbitDesign

/-!
# The exact threshold budget on a ring network

A budget permits an arbitrary choice of real thresholds. A solution
exists precisely when a subset of the finite admissible grid, of the
same or smaller size, hits every set of cuts forced by an outsider.
The measurements are shared across the whole bank of thresholds.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorOrbit
open Equiv Set
noncomputable section

variable {J A I : Type} {E : J → ℝ} {R : A → J → J → Prop}
  {r : ℝ} {K H : Set A} {n : ℕ}

/-- The hitting problem has one set for each candidate outside H. -/
def Covers (K H : Set A) (R : A → J → J → Prop) (E : J → ℝ) (r : ℝ) (n : ℕ) :=
  ∃ U ⊆ grid (combined R H) E r, U.ncard ≤ n ∧
    ∀ g ∈ K \ H, ∃ t ∈ U, t ∈ separates (R g) E r

theorem budget_iff [Fintype J] (hr : 0 ≤ r) (sub : H ⊆ K) :
    (∃ T : Set ℝ, T.Finite ∧ T.ncard ≤ n ∧ Design K H R E r T) ↔
      Covers K H R E r n := by
  constructor
  · rintro ⟨T,fin,c,d⟩
    obtain ⟨a,b⟩ := (design_iff hr sub).mp d
    let G := grid (combined R H) E r
    have pick (t : ℝ) : ∃ u, ∀ g, t ∈ T → t ∈ separates (R g) E r →
        u ∈ G ∧ u ∈ separates (R g) E r := by
      by_cases test : ∃ g, t ∈ T ∧ t ∈ separates (R g) E r
      · obtain ⟨_,ht,h⟩ := test
        obtain ⟨u,m,w⟩ := round_all (Set.disjoint_left.mp a ht) h
        exact ⟨u,fun _ _ e => ⟨m,w _ e⟩⟩
      exact ⟨t,fun g ht h => (test ⟨g,ht,h⟩).elim⟩
    choose f hf using pick
    refine ⟨(f '' T) ∩ G,inter_subset_right,?_,?_⟩
    · exact (Set.ncard_le_ncard inter_subset_left (fin.image f)).trans
        ((Set.ncard_image_le fin).trans c)
    intro g hg
    obtain ⟨t,ht,h⟩ := b g hg
    exact ⟨f t,⟨⟨t,ht,rfl⟩,(hf t g ht h).1⟩,(hf t g ht h).2⟩
  rintro ⟨U,u,m,w⟩
  exact ⟨U,(grid_size _ _ _).1.subset u,m,(design_iff hr sub).mpr
    ⟨Set.disjoint_left.mpr (fun _ h => (u h).2),w⟩⟩

/-- Every permutation of atoms acts on ordered pairs. -/
def action (g : Perm I) (x y : I × I) := move g x = y

/-- The mask of an entire threshold family is restricted to the
candidate group of the underlying chemical graph. -/
def observed (G : Set (Perm I)) (D : Table I) (T : Set ℝ) :=
  {g ∈ G | ∀ t ∈ T, g ∈ mask (cut D t)}

variable {G L : Set (Perm I)} {D : Table I} {T : Set ℝ}

theorem observed_iff {g : Perm I} :
    g ∈ observed G D T ↔ g ∈ G ∧ Consistent (action g) D T := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    rintro t ht x _ (rfl : move g x = _)
    exact cut_iff.mp (h _ ht) _
  exact fun ⟨k,h⟩ => ⟨k,fun t a => cut_iff.mpr fun x => h t a x _ rfl⟩

theorem exact_iff (sub : L ⊆ G) :
    (∀ F, Within D F r → observed G F T = L) ↔ Design G L action D r T := by
  constructor
  · intro a F ok g k
    rw [← a F ok,observed_iff,and_iff_right k]
  intro a F ok
  ext g
  rw [observed_iff]
  exact ⟨fun ⟨k,c⟩ => (a F ok g k).mp c,fun h => ⟨sub h,(a F ok g (sub h)).mpr h⟩⟩

theorem ring_budget [Fintype I] (hr : 0 ≤ r) (sub : L ⊆ G) :
    (∃ T : Set ℝ, T.Finite ∧ T.ncard ≤ n ∧ ∀ F, Within D F r → observed G F T = L) ↔
      Covers G L action D r n := by
  simp only [exact_iff sub]
  exact budget_iff hr sub

theorem ring_synthesis [Fintype I] (hr : 0 ≤ r) (sub : L ⊆ G) :
    (∃ T : Set ℝ, ∀ F, Within D F r → observed G F T = L) ↔
      ∀ F, Within D F r → observed G F (grid (shift L) D r) = L := by
  simp only [exact_iff sub]
  exact synthesis hr sub

theorem read_all : observed G D univ = G ∩ mask D := by
  ext g
  constructor
  · rintro ⟨k,c⟩
    refine ⟨k,fun i j => ?_⟩
    have h (t : ℝ) : D (i,j) < t ↔ D (g i,g j) < t :=
      cut_iff.mp (c t (mem_univ _)) (i,j)
    exact le_antisymm (le_of_not_gt fun a => (lt_irrefl _) ((h _).mp a))
      (le_of_not_gt fun a => (lt_irrefl _) ((h _).mpr a))
  rintro ⟨k,e⟩
  exact ⟨k,fun t _ => cut_iff.mpr fun ⟨i,j⟩ => by
    change _ ↔ D (g i,g j) < t
    rw [e i j]⟩

assert_kernel_only budget_iff
assert_kernel_only observed_iff
assert_kernel_only exact_iff
assert_kernel_only ring_budget
assert_kernel_only ring_synthesis
assert_kernel_only read_all
end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorOrbit

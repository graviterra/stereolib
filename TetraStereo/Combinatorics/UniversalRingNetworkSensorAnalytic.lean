import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Generic symmetry on one analytic branch

The parameters run through one open connected region. Each entry of the
distance table is analytic there. No rank or injectivity assumption on the
parametrization is needed. The permutations that fix the whole branch are
exactly the generic stabilizer among any finite family of candidates.

Individual failures can be witnessed at different parameters, even far from
the desired observation. Analytic continuation and openness of each failure
put all the failures at one point in *every* nonempty open window of this
branch. The argument does not move between distinct branches.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorAnalytic
open HexagonStrip Filter Topology Set Equiv Flex
noncomputable section

variable {I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Chart (U : Set X) (F : X → Table I) : Prop where
  region : IsOpen U
  connected : IsPreconnected U
  entry : ∀ ij, AnalyticOnNhd ℝ (fun x => F x ij) U

def core (U : Set X) (F : X → Table I) : Set (Perm I) :=
  {g | ∀ x ∈ U, g ∈ mask (F x)}

def avoid (U : Set X) (F : X → Table I) (S : Set (Perm I)) : Set X :=
  {x | x ∈ U ∧ ∀ g ∈ S, g ∉ mask (F x)}

variable {U W : Set X} {F : X → Table I} {g : Perm I} {S K : Set (Perm I)}

theorem Chart.rigid (h : Chart U F) {x : X} (hx : x ∈ U)
    (localFix : ∀ᶠ y in 𝓝 x, g ∈ mask (F y)) : g ∈ core U F := by
  intro y hy i j
  exact (h.entry (g i,g j)).eqOn_of_preconnected_of_eventuallyEq (h.entry (i,j))
    h.connected hx (localFix.mono fun _ t => t i j) hy

theorem Chart.avoid_open (h : Chart U F) (fin : S.Finite) : IsOpen (avoid U F S) := by
  rw [isOpen_iff_eventually]
  rintro x ⟨u,v⟩
  refine (h.region.eventually_mem u).and ((eventually_all_finite fin).mpr ?_)
  intro a ha
  have bad : ¬ ∀ i j, F x (a i,a j) = F x (i,j) := v a ha
  push Not at bad
  obtain ⟨i,j,d⟩ := bad
  have m := (h.entry (a i,a j) x u).continuousAt
  have n := (h.entry (i,j) x u).continuousAt
  exact ((m.ne_iff_eventually_ne n).mp d).mono fun _ ne fixed => ne (fixed i j)

/-- A finite collection of nonidentities of analytic functions can all
be witnessed in the very same window. -/
theorem Chart.meet (h : Chart U F) (fin : S.Finite)
    (split : ∀ g ∈ S, ∃ y ∈ U, g ∉ mask (F y))
    (op : IsOpen W) (point : (U ∩ W).Nonempty) : (W ∩ avoid U F S).Nonempty := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x,u,w⟩ := point
    exact ⟨x,w,u,fun _ no => no.elim⟩
  | @insert a T _ ft ih =>
    obtain ⟨x,w,f⟩ := ih (fun g t => split g (mem_insert_of_mem a t))
    obtain ⟨z,u,n⟩ := split a (mem_insert _ _)
    by_contra no
    apply n
    refine h.rigid f.1 ?_ z u
    filter_upwards [op.mem_nhds w,(h.avoid_open ft).mem_nhds f] with y wy fy
    by_contra b
    apply no
    refine ⟨y,wy,fy.1,?_⟩
    rintro _ (rfl|m)
    · exact b
    exact fy.2 _ m

theorem Chart.avoid_dense_iff (h : Chart U F) (fin : S.Finite) (ne : U.Nonempty) :
    U ⊆ closure (avoid U F S) ↔ ∀ g ∈ S, ∃ y ∈ U, g ∉ mask (F y) := by
  constructor
  · intro d g m
    obtain ⟨x,u⟩ := ne
    obtain ⟨y,e⟩ := (mem_closure_iff_frequently.mp (d u)).exists
    exact ⟨y,e.1,e.2 g m⟩
  intro split x u
  exact mem_closure_iff.mpr fun _ op w => h.meet fin split op ⟨x,u,w⟩

/-- Intersecting all stabilizers on a branch recovers the actual
stabilizer on a dense open part of the branch. -/
theorem Chart.generic (h : Chart U F) (fin : K.Finite) :
    let locus := {x | x ∈ U ∧ K ∩ mask (F x) = K ∩ core U F}
    IsOpen locus ∧ U ⊆ closure locus := by
  have eq : {x | x ∈ U ∧ K ∩ mask (F x) = K ∩ core U F} =
      avoid U F (K \ core U F) := by
    ext x
    constructor
    · rintro ⟨u,e⟩
      refine ⟨u,fun g m t => m.2 ?_⟩
      have z : g ∈ K ∩ mask (F x) := ⟨m.1,t⟩
      rw [e] at z
      exact z.2
    rintro ⟨u,a⟩
    refine ⟨u,Set.Subset.antisymm ?_ (fun g m => ⟨m.1,m.2 x u⟩)⟩
    exact fun g m => ⟨m.1,Classical.byContradiction fun b => a g ⟨m.1,b⟩ m.2⟩
  dsimp only
  rw [eq]
  refine ⟨h.avoid_open fin.diff,fun x u => (h.avoid_dense_iff fin.diff ⟨x,u⟩).mpr ?_ u⟩
  rintro g ⟨_,b⟩
  exact (not_forall.mp b).imp fun _ v => Classical.not_imp.mp v

/-- Robust survival for any observation predicate, including an exact
prescribed observation stabilizer. No regularity of the observation is
required. Interior is taken in the analytic parameters. -/
theorem Chart.window_iff (h : Chart U F) (fin : S.Finite) (P : Table I → Prop) :
    (interior {x | x ∈ avoid U F S ∧ P (F x)}).Nonempty ↔
      (interior {x | x ∈ U ∧ P (F x)}).Nonempty ∧
      ∀ g ∈ S, ∃ y ∈ U, g ∉ mask (F y) := by
  constructor
  · rintro ⟨x,r⟩
    have sub : {x | x ∈ avoid U F S ∧ P (F x)} ⊆ {x | x ∈ U ∧ P (F x)} :=
      fun _ m => ⟨m.1.1,m.2⟩
    have a := (interior_subset r).1
    exact ⟨⟨x,interior_mono sub r⟩,fun g m => ⟨x,a.1,a.2 g m⟩⟩
  rintro ⟨⟨x,r⟩,b⟩
  obtain ⟨y,w,a⟩ := h.meet fin b isOpen_interior ⟨x,(interior_subset r).1,r⟩
  refine ⟨y,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp w,(h.avoid_open fin).mem_nhds a] with t pt at'
  exact ⟨at',pt.2⟩

/-- If a sensor is locally unchanged at one parameter, its entire
reading recurs on symmetry-breaking placements arbitrarily close by. -/
theorem Chart.recur_iff (h : Chart U F) (fin : S.Finite) {x : X} (u : x ∈ U)
    {Y : Type} (read : Table I → Y) (stable : ∀ᶠ y in 𝓝 x, read (F y) = read (F x)) :
    (∃ᶠ y in 𝓝 x, y ∈ avoid U F S ∧ read (F y) = read (F x)) ↔
      ∀ g ∈ S, ∃ y ∈ U, g ∉ mask (F y) := by
  constructor
  · intro r g a
    obtain ⟨y,m,_⟩ := r.exists
    exact ⟨y,m.1,m.2 g a⟩
  intro b
  exact (mem_closure_iff_frequently.mp ((h.avoid_dense_iff fin ⟨x,u⟩).mpr b u)).and_eventually stable

assert_kernel_only Chart.rigid
assert_kernel_only Chart.avoid_open
assert_kernel_only Chart.meet
assert_kernel_only Chart.avoid_dense_iff
assert_kernel_only Chart.generic
assert_kernel_only Chart.window_iff
assert_kernel_only Chart.recur_iff

end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorAnalytic


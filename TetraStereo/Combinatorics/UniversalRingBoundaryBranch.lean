import TetraStereo.Combinatorics.UniversalRingBoundaryFiber
import TetraStereo.Combinatorics.UniversalRingBoundaryWindow
import Mathlib.Data.Set.Card

/-!
# Detecting symmetry emergence without a symmetry count in the test

For any faithful unlabelled measurement, distinct nearby representatives
of one reading collide at D precisely when D gains a symmetry. If the
constraints respect relabelling, both representatives can be taken
feasible. The actual local multiplicity is an index of stabilizers.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Filter Topology Set HexagonStrip
noncomputable section

variable {I Y : Type} [Fintype I] [DecidableEq I] (m : Marking I) (S : Set (Table I))
  {read : Table I → Y}

/-- Only the first representative is required to satisfy the constraints. -/
def Collides (read : Table I → Y) (D : S) :=
  ∀ W ∈ 𝓝 D.val, ∃ E : S, E.val ∈ W ∧ ∃ F ∈ W, read E.val = read F ∧ E.val ≠ F

omit [DecidableEq I] in
theorem collision_iff (h : Faithful m read) (D : S) :
    Collides S read D ↔ Emerges m S D := by
  constructor
  · intro hit
    by_contra none
    have retain : ∀ᶠ E : S in 𝓝 D, ∀ g, Allowed m g → Preserved D.val g →
        Preserved E.val g := by
      rw [eventually_all]
      intro g
      by_cases ha : Allowed m g ∧ Preserved D.val g
      · have shut : D ∉ closure {E : S | ¬ Preserved E.val g} :=
          fun cl => none ⟨g,ha.1,ha.2,cl⟩
        rw [mem_closure_iff_frequently, not_frequently] at shut
        exact shut.mono fun _ ne _ _ => not_not.mp ne
      exact Eventually.of_forall fun _ a d => (ha ⟨a,d⟩).elim
    rw [Filter.Eventually, nhds_subtype_eq_comap] at retain
    obtain ⟨U,u,sub⟩ := Filter.mem_comap.mp retain
    obtain ⟨W,w,sep⟩ := isolate D.val
    obtain ⟨E,e,F,f,eq,ne⟩ := hit (U ∩ W) (inter_mem u w)
    obtain ⟨g,a,rfl⟩ := (h _ _).mp eq
    have p : Preserved E.val g := sub (a := E) e.1 g a (sep _ e.2 g f.2)
    exact ne ((relabel_iff g E.val).mpr p).symm
  rintro ⟨g,a,p,cl⟩ W w
  have stays : ∀ᶠ E : S in 𝓝 D, E.val ∈ W := continuous_subtype_val.continuousAt w
  have v : W ∈ 𝓝 (relabel g D.val) := by rwa [(relabel_iff _ _).mpr p]
  have copiesNear : ∀ᶠ E : S in 𝓝 D, relabel g E.val ∈ W :=
    ((relabel_cont g).comp continuous_subtype_val).continuousAt (x := D) v
  obtain ⟨E,ne,e,f⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually
    (stays.and copiesNear)).exists
  exact ⟨E,e,_,f,(h _ _).mpr ⟨g,a,rfl⟩,fun eq => ne ((relabel_iff _ _).mp eq.symm)⟩

theorem local_count (h : Faithful m read) (D : S) :
    ∃ W ∈ 𝓝 D.val, ∀ V ∈ 𝓝 D.val, V ⊆ W → ∀ᶠ E : S in 𝓝 D,
      (V ∩ {F | read E.val = read F}).ncard * (fixes m S E).card =
        (fixes m S D).card := by
  obtain ⟨W,w,near⟩ := local_fiber m S h D
  refine ⟨W,w,fun V v sub => ?_⟩
  filter_upwards [near V v sub, locally_multiplicity m S D] with E f eq
  rw [← f, Set.ncard_coe_finset]
  exact eq

def Stable := ∀ g, Allowed m g → ∀ E ∈ S, relabel g E ∈ S

theorem branch_iff (h : Faithful m read) (stable : Stable m S) (D : S) :
    D ∈ frontier (below (fixes m S) (fixes m S D).card) ↔
      ∀ W ∈ 𝓝 D.val, ¬ Set.InjOn read (W ∩ S) := by
  rw [boundary_iff, ← collision_iff m S h]
  constructor
  · intro hit W w inj
    obtain ⟨E,e,F,f,eq,ne⟩ := hit W w
    obtain ⟨g,a,rfl⟩ := (h _ _).mp eq
    exact ne (inj ⟨e,E.property⟩ ⟨f,stable g a _ E.property⟩ eq)
  intro fail W w
  by_contra none
  exact fail W w (fun E e F f eq => by_contra fun ne =>
    none ⟨⟨E,e.2⟩,e.1,F,f.1,eq,ne⟩)

theorem branch_window {U : Set (I → V)} (hn : 3 ≤ Fintype.card I)
    (hu : IsOpen U) (stable : Stable m (table '' U)) (h : Faithful m read)
    {p : I → V} (hp : p ∈ U) :
    (∀ W ∈ 𝓝 (table p), ¬ Set.InjOn read (W ∩ table '' U)) ↔
      ∃ g : Perm I, Allowed m g ∧ g ≠ 1 ∧
        ∃ R : UniversalStereo.Path.Motion, ∀ i, R (p i) = p (g i) := by
  exact (branch_iff m _ h stable ⟨_,p,hp,rfl⟩).symm.trans (boundary_in_window m U hn hu hp)

assert_kernel_only collision_iff
assert_kernel_only local_count
assert_kernel_only branch_iff
assert_kernel_only branch_window

end
end TetraStereo.Combinatorics.RingBoundary

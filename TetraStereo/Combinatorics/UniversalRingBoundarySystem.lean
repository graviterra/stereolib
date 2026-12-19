import TetraStereo.Combinatorics.UniversalRingBoundaryPeak
import TetraStereo.Combinatorics.UniversalRingBoundaryThreshold
import TetraStereo.Combinatorics.UniversalRingBoundaryCycle

/-!
# Equivalent signatures for a whole ring system

Use all atom and bond colors, all pair distances, and any faithful
unlabelled reading. In open placement windows the largest local
multiplicity of one reading equals the number of scalar threshold
boundaries hit at the center. It exceeds one exactly where local
injectivity fails. No invariance of the open window is assumed.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Filter Topology Set HexagonStrip
noncomputable section
open scoped Classical

variable {I Y : Type} [Fintype I] [DecidableEq I] (m : Marking I)
  {U : Set (I → V)} {p : I → V} {read : Table I → Y}

def groupList := (Finset.univ : Finset (Perm I)).filter (Allowed m)

def hits (U : Set (I → V)) (p : I → V) : ℕ :=
  ((Finset.range (groupList m).card).filter (fun j =>
    let T := bondThreshold (fun _ _ => True) (groupList m) (j+1)
    T p ∈ frontier (T '' U))).card

theorem hits_count (hu : IsOpen U) (hp : p ∈ U) :
    hits m U p = (fixes m (table '' U) ⟨_,p,hp,rfl⟩).card := by
  have ct : Continuous (fun t : ℝ => t • p) := by fun_prop
  unfold hits
  rw [bondThreshold_count _ _ ((hu.preimage ct).mem_nhds (by simpa using hp))]
  apply congrArg Finset.card
  ext g
  simp [bondFixes,groupList,mem_fixes,Preserved,table]

theorem peak_equals_hits (h : Faithful m read) (hn : 3 ≤ Fintype.card I)
    (hu : IsOpen U) (hp : p ∈ U) :
    ∃ W ∈ 𝓝 (table p), ∀ B ∈ 𝓝 (table p), B ⊆ W →
      IsGreatest (localSizes read (B ∩ table '' U)) (hits m U p) := by
  rw [hits_count m hu hp]
  exact peak m h hn hu hp

theorem hits_iff (hu : IsOpen U) (hp : p ∈ U) :
    1 < hits m U p ↔ Symmetric m (table p) := by
  have free := Set.ext_iff.mp (free_below m (table '' U)) ⟨_,p,hp,rfl⟩
  change ¬ Symmetric m (table p) ↔ (fixes m (table '' U) ⟨_,p,hp,rfl⟩).card < 2 at free
  rw [← hits_count m hu hp] at free
  exact (show 1 < hits m U p ↔ ¬ hits m U p < 2 by omega).trans
    (free.not.symm.trans not_not)

def Branches (U : Set (I → V)) (read : Table I → Y) (p : I → V) :=
  ∀ W ∈ 𝓝 (table p), ¬ Set.InjOn read (W ∩ table '' U)

theorem branches_iff (h : Faithful m read) (hn : 3 ≤ Fintype.card I)
    (hu : IsOpen U) (hp : p ∈ U) :
    Branches U read p ↔ Symmetric m (table p) := by
  constructor
  · intro fail
    apply (emerges_in_window m U hn hu ⟨_,p,hp,rfl⟩).mp
    apply (collision_iff m _ h _).mp
    intro W w
    by_contra none
    exact fail W w (fun E e F f eq => by_contra fun ne =>
      none ⟨⟨E,e.2⟩,e.1,F,f.1,eq,ne⟩)
  intro sym W w inj
  obtain ⟨V,v,peakAt⟩ := peak_equals_hits m h hn hu hp
  obtain ⟨E,_,e⟩ := (peakAt (V ∩ W) (inter_mem v w) inter_subset_left).1
  have many := (hits_iff m hu hp).mpr sym
  rw [← e] at many
  obtain ⟨⟨F,f,G,g,ne⟩,_⟩ := Set.one_lt_ncard_iff_nontrivial_and_finite.mp many
  exact ne (inj ⟨f.1.1.2,f.1.2⟩ ⟨g.1.1.2,g.1.2⟩ ((Eq.symm f.2).trans g.2))

theorem system_iff (h : Faithful m read) (hn : 3 ≤ Fintype.card I)
    (hu : IsOpen U) (hp : p ∈ U) :
    Branches U read p ↔
      (⟨table p,p,hp,rfl⟩ : table '' U) ∈
        frontier {E : table '' U | ¬ Symmetric m E.val} := by
  rw [branches_iff m h hn hu hp,free_frontier m U hn hu]

theorem spatial_branch (h : Faithful m read) (hn : 3 ≤ Fintype.card I)
    (hu : IsOpen U) (hp : p ∈ U) :
    Branches U read p ↔ ∃ g : Perm I, Allowed m g ∧ g ≠ 1 ∧
      ∃ R : UniversalStereo.Path.Motion, ∀ i, R (p i) = p (g i) :=
  (branches_iff m h hn hu hp).trans (symmetric_iff m p)

theorem cycle_branch {n : ℕ} [NeZero n] {mark : Marking (Fin n)}
    {R : Table (Fin n) → Y} {A : Set (Fin n → V)} {q : Fin n → V}
    (h : Faithful mark R) (hn : 3 ≤ n) (sk : Scan.Skeleton mark)
    (hu : IsOpen A) (hp : q ∈ A) (P : Scan.Powers n) :
    Scan.signal mark (table q) P ↔ Branches A R q := by
  rw [Scan.cycle_iff hn sk,branches_iff mark h (by simpa using hn) hu hp]

assert_kernel_only hits_count
assert_kernel_only peak_equals_hits
assert_kernel_only hits_iff
assert_kernel_only branches_iff
assert_kernel_only system_iff
assert_kernel_only spatial_branch
assert_kernel_only cycle_branch

end
end TetraStereo.Combinatorics.RingBoundary

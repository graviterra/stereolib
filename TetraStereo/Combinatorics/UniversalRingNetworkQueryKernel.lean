import TetraStereo.Combinatorics.UniversalRingNetworkCriterion
import TetraStereo.Combinatorics.UniversalRingNetworkQueryChords

/-!
# The obstruction visible in the complement of the graph

Fixed distances leave only unordered nonedges to test a candidate.
A candidate fixing each such pair is invisible in every feasible
window. Its support is confined to isolated vertices and isolated
edges of the graph complement. When nonedge distances can be told
apart across the window this describes the entire invisible subgroup.
Different comparisons may use different placements.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network
open Equiv Set HexagonStrip Flex

variable {I : Type} {bond : I → I → Prop} {p : I → V} {g : Perm I}
  {X : Set (Table I)} {i j : I}

def Missing (bond : I → I → Prop) (i j : I) :=
  i ≠ j ∧ ¬ bond i j ∧ ¬ bond j i

theorem Missing.flip (h : Missing bond i j) : Missing bond j i :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

/-- Kernel of the action on unordered nonedges, when restricted to
permutations preserving the bond relation. -/
def KeepsPairs (bond : I → I → Prop) (g : Perm I) :=
  ∀ i j, Missing bond i j → s(g i,g j) = s(i,j)

theorem KeepsPairs.swap (h : KeepsPairs bond g) (moved : g i ≠ i)
    (e : Missing bond i j) : g i = j ∧ g j = i :=
  (Sym2.eq_iff.mp (h i j e)).resolve_left (fun fixed => moved fixed.1)

/-- Every moved site either has no missing neighbour, or is exchanged
with its sole missing neighbour, which also has no other. -/
theorem keepsPairs_iff : KeepsPairs bond g ↔
    ∀ i, g i ≠ i → (∀ j, ¬ Missing bond i j) ∨
      (Missing bond i (g i) ∧ g (g i) = i ∧
        (∀ j, Missing bond i j → j = g i) ∧ (∀ j, Missing bond (g i) j → j = i)) := by
  constructor
  · intro h i moved
    by_cases ex : ∃ j, Missing bond i j
    · obtain ⟨j,e⟩ := ex
      obtain ⟨rfl,back⟩ := h.swap moved e
      have ne : g (g i) ≠ g i := g.injective.ne moved
      exact .inr ⟨e,back,fun _ u => (h.swap moved u).1.symm,
        fun _ u => (h.swap ne u).1.symm.trans back⟩
    exact .inl (fun j e => ex ⟨j,e⟩)
  intro h i j e
  apply Sym2.eq_iff.mpr
  by_cases hi : g i = i
  · left
    refine ⟨hi,?_⟩
    by_contra hj
    obtain ⟨_,_,unique,_⟩ := (h j hj).resolve_left (fun none => none i e.flip)
    exact e.1 (g.injective (hi.trans (unique i e.flip)))
  obtain ⟨_,back,unique,_⟩ := (h i hi).resolve_left (fun none => none j e)
  exact .inr ⟨(unique j e).symm,by rw [unique j e,back]⟩

theorem KeepsPairs.blind_mem (h : KeepsPairs bond g) (cand : g ∈ candidates bond p)
    (real : X ⊆ family bond (table p)) : g ∈ blind (candidates bond p) X := by
  refine ⟨cand,fun E he => ?_⟩
  obtain ⟨_,⟨q,_,rfl⟩,lock⟩ := real he
  intro i j
  by_cases a : i = j
  · simp [a,table]
  by_cases b : bond i j
  · rw [lock _ _ ((cand.1 i j).mpr b),lock _ _ b,cand.2 i j]
  by_cases c : bond j i
  · have u := (lock _ _ ((cand.1 j i).mpr c)).trans ((cand.2 j i).trans (lock j i c).symm)
    simpa only [table,norm_sub_rev (q (g j)) (q (g i)),norm_sub_rev (q j) (q i)] using u
  rcases Sym2.eq_iff.mp (h i j ⟨a,b,c⟩) with ⟨e,f⟩|⟨e,f⟩
  · rw [e,f]
  rw [e,f,table,table,norm_sub_rev]

/-- Every two different unordered nonedges can be distinguished. This
does not require a single configuration distinguishing all of them. -/
def DistinctChords (bond : I → I → Prop) (X : Set (Table I)) :=
  ∀ i j k l, Missing bond i j → Missing bond k l → s(i,j) ≠ s(k,l) →
    ∃ E ∈ X, E (i,j) ≠ E (k,l)

theorem blind_chords (real : X ⊆ family bond (table p)) (dist : DistinctChords bond X)
    (cand : g ∈ candidates bond p) :
    g ∈ blind (candidates bond p) X ↔ KeepsPairs bond g := by
  refine ⟨fun h i j e => ?_,fun c => c.blind_mem cand real⟩
  by_contra neq
  have e' : Missing bond (g i) (g j) :=
    ⟨g.injective.ne e.1,mt (cand.1 i j).mp e.2.1,mt (cand.1 j i).mp e.2.2⟩
  obtain ⟨E,inX,ne⟩ := dist _ _ _ _ e' e neq
  exact ne (h.2 E inX i j)

theorem joint_chords [Fintype I] (w : Window bond p X) (dist : DistinctChords bond X) :
    JointIdentifies bond p X ↔ ∀ g ∈ candidates bond p, KeepsPairs bond g → g = 1 := by
  rw [joint_criterion w,separates_iff,eq_bot_iff]
  exact ⟨fun h g hg k => h (k.blind_mem hg w.real),
    fun h g hg => h g hg.1 ((blind_chords w.real dist hg.1).mp hg)⟩

theorem joint_two_chords [Fintype I] (w : Window bond p X) (dist : DistinctChords bond X)
    (two : ∀ i, ∃ j k, j ≠ k ∧ Missing bond i j ∧ Missing bond i k) :
    JointIdentifies bond p X := by
  rw [joint_chords w dist]
  intro g _ h
  apply Equiv.ext
  intro i
  change g i = i
  by_contra ne
  obtain ⟨j,k,d,e,f⟩ := two i
  exact d ((h.swap ne e).1.symm.trans (h.swap ne f).1)

theorem joint_complement [Fintype I] (w : Window bond p X)
    (dist : DistinctChords bond ((fun E => E - table p) '' X)) :
    ¬ JointIdentifies bond p X ↔ ∃ g ∈ candidates bond p, g ≠ 1 ∧
      ∀ i, g i ≠ i → (∀ j, ¬ Missing bond i j) ∨
        (Missing bond i (g i) ∧ g (g i) = i ∧
          (∀ j, Missing bond i j → j = g i) ∧ (∀ j, Missing bond (g i) j → j = i)) := by
  have d : DistinctChords bond X := by
    intro i j k l e f ne
    obtain ⟨_,⟨E,inX,rfl⟩,unequal⟩ := dist i j k l e f ne
    refine ⟨E,inX,fun eq => unequal ?_⟩
    simp only [Pi.sub_apply, eq, cell_refines (w.real inX).1 eq]
  rw [joint_chords w d]
  simp only [← keepsPairs_iff]
  exact ⟨fun h => by
    by_contra no
    exact h (fun g hg k => Classical.byContradiction fun ne => no ⟨g,hg,ne,k⟩),
    fun ⟨g,hg,ne,k⟩ h => ne (h g hg k)⟩

assert_kernel_only Missing.flip
assert_kernel_only KeepsPairs.swap
assert_kernel_only keepsPairs_iff
assert_kernel_only KeepsPairs.blind_mem
assert_kernel_only blind_chords
assert_kernel_only joint_chords
assert_kernel_only joint_two_chords
assert_kernel_only joint_complement

end TetraStereo.Combinatorics.RingBoundary.Network

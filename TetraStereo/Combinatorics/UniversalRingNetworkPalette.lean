import TetraStereo.Combinatorics.UniversalOrbitPerm
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.ProdSigma

/-!
# A finite catalogue of hidden markings on a known graph

Permutations test equality of marks, so the unknown alphabet can be removed.
Enumerate partitions of the sites and, independently, of the *existing ordered
edges*. Nonedges always carry zero. This works with arbitrary overlaps of
cycles, directed edges, repeated colours and no prescribed symmetry group.

`paletteOn` runs on a supplied site list. Only the convenience wrapper
`palette` uses a noncomputable choice of ordering for an abstract finite type.
Different partitions can still give the same group.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open Universal.Choice.Orbit

variable {I : Type}

/-- The observed support of the bond table, with zero reserved for absence. -/
def Marks (bond : I → I → Prop) (m : Marking I) : Prop :=
  ∀ i j, m.bond i j ≠ 0 ↔ bond i j

variable [DecidableEq I]

/-- Add a new class (zero) or join exactly one existing class. Shift old
labels to reserve zero. Deduplication prevents branching once per class member. -/
def colourings : List I → List (I → ℕ)
  | [] => [fun _ => 0]
  | x :: xs => (colourings xs).flatMap fun g =>
      (0 :: xs.map (fun y => g y + 1)).dedup.map fun c =>
        fun z => if z = x then c else g z + 1

/-- Every equivalence pattern induced by an unbounded colour table occurs. -/
theorem colourings_complete (xs : List I) (f : I → ℕ) :
    ∃ g ∈ colourings xs, ∀ i ∈ xs, ∀ j ∈ xs, g i = g j ↔ f i = f j := by
  induction xs with
  | nil => exact ⟨fun _ => 0,by simp [colourings],by simp⟩
  | cons x xs ih =>
    obtain ⟨g,hg,eqs⟩ := ih
    have choice : ∃ c ∈ (0 :: xs.map (fun y => g y + 1)),
        ∀ y ∈ xs, c = g y + 1 ↔ f x = f y := by
      by_cases h : ∃ y ∈ xs, f x = f y
      · obtain ⟨y,hy,e⟩ := h
        refine ⟨g y + 1,List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨y,hy,rfl⟩)),?_⟩
        intro z hz
        simpa only [Nat.succ.injEq,e] using eqs y hy z hz
      · refine ⟨0,List.mem_cons_self,?_⟩
        intro y hy
        exact iff_of_false (Nat.zero_ne_add_one _) (fun e => h ⟨y,hy,e⟩)
    obtain ⟨c,hc,ec⟩ := choice
    refine ⟨fun z => if z = x then c else g z + 1,
      List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨c,List.mem_dedup.mpr hc,rfl⟩⟩,?_⟩
    intro i hi j hj
    by_cases ei : i = x
    · subst i
      by_cases ej : j = x
      · simp [ej]
      simpa only [if_pos rfl,if_neg ej] using ec j ((List.mem_cons.mp hj).resolve_left ej)
    have hi' := (List.mem_cons.mp hi).resolve_left ei
    by_cases ej : j = x
    · subst j
      simp only [if_neg ei]
      exact ⟨fun h => ((ec i hi').mp h.symm).symm,fun h => ((ec i hi').mpr h.symm).symm⟩
    simp only [if_neg ei,if_neg ej,Nat.succ.injEq]
    exact eqs i hi' j ((List.mem_cons.mp hj).resolve_left ej)

variable (bond : I → I → Prop) [DecidableRel bond]

private def edges (sites : List I) : List (I × I) :=
  (sites.product sites).filter fun p => decide (bond p.1 p.2)

private def painted (u : I → ℕ) (v : I × I → ℕ) : Marking I :=
  ⟨u,fun i j => if bond i j then v (i,j) + 1 else 0⟩

/-- Executable search catalogue. The input list need only cover the sites. -/
def paletteOn (sites : List I) : List (Marking I) :=
  (colourings sites).flatMap fun u => (colourings (edges bond sites)).map (painted bond u)

theorem paletteOn_sound (sites : List I) {m : Marking I}
    (h : m ∈ paletteOn bond sites) : Marks bond m := by
  obtain ⟨u,_,hv⟩ := List.mem_flatMap.mp h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
  intro i j
  by_cases hij : bond i j <;> simp [painted,hij]

theorem paletteOn_complete (sites : List I) (full : ∀ i, i ∈ sites)
    (m : Marking I) (hm : Marks bond m) :
    ∃ m' ∈ paletteOn bond sites, ∀ g, Allowed m' g ↔ Allowed m g := by
  obtain ⟨u,hu,uk⟩ := colourings_complete sites m.kind
  obtain ⟨v,hv,vb⟩ := colourings_complete (edges bond sites) (fun p => m.bond p.1 p.2)
  have mem : ∀ i j, bond i j → (i,j) ∈ edges bond sites := by
    intro i j hij
    exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨full i,full j⟩,decide_eq_true hij⟩
  have zero : ∀ i j, ¬ bond i j → m.bond i j = 0 :=
    fun i j h => not_ne_iff.mp (fun ne => h ((hm i j).mp ne))
  refine ⟨painted bond u v,List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩,?_⟩
  intro g
  refine and_congr (forall_congr' fun i => uk (g i) (full _) i (full _))
    (forall_congr' fun i => forall_congr' fun j => ?_)
  by_cases a : bond (g i) (g j)
  · by_cases b : bond i j
    · simpa only [painted,if_pos a,if_pos b,Nat.succ.injEq] using
        vb _ (mem _ _ a) _ (mem _ _ b)
    simp [painted,a,b,zero _ _ b,(hm _ _).mpr a]
  by_cases b : bond i j
  · simp [painted,a,b,zero _ _ a,Ne.symm ((hm _ _).mpr b)]
  simp [painted,a,b,zero _ _ a,zero _ _ b]

variable [Fintype I]

/-- Order-free specification via any enumeration of the finite site type. -/
noncomputable def palette : List (Marking I) :=
  paletteOn bond Finset.univ.toList

theorem palette_sound {m : Marking I} (h : m ∈ palette bond) : Marks bond m :=
  paletteOn_sound bond _ h

theorem palette_complete (m : Marking I) (hm : Marks bond m) :
    ∃ m' ∈ palette bond, ∀ g, Allowed m' g ↔ Allowed m g :=
  paletteOn_complete bond Finset.univ.toList (by simp) m hm

/-- A directed triangle has five vertex partitions and five ordered-edge partitions. -/
theorem directed_triangle_palette :
    (paletteOn (fun i j : ℕ => j = (i+1)%3) [0,1,2]).length = 25 := by decide

assert_kernel_only directed_triangle_palette
assert_kernel_only colourings_complete
assert_kernel_only paletteOn_sound
assert_kernel_only paletteOn_complete
assert_kernel_only palette_sound
assert_kernel_only palette_complete

end TetraStereo.Combinatorics.RingBoundary.Network

import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import TetraStereo.Combinatorics.UniversalRingNetworkHingeTurn
import Mathlib.Data.Fintype.Perm

/-!
# Exact separation by moving whole hinged fragments

A fragment may have any internal graph. Every bond crossing its boundary
must end at one of two fixed sites on the stationary side. A candidate is
detectable when it takes a cross-fragment pair off the axis to a pair on
one side. Different candidates may use overlapping fragments. Openness and
finite repair put all these distinctions in one common nearby placement.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set Equiv Recover Flex

variable {I : Type} {bond : I → I → Prop} {p q : I → V}

/-- The two boundary sites need not be bonded to one another. -/
def BlockHinges (bond : I → I → Prop) (p : I → V) : Prop :=
  ∀ g ∈ candidates bond p, g ≠ 1 →
    ∃ (S : Set I) (i j a b : I), i ∈ S ∧ j ∉ S ∧ (g i ∈ S ↔ g j ∈ S) ∧
      (∀ x ∈ S, ∀ y ∉ S, bond x y ∨ bond y x → y = a ∨ y = b) ∧
      Triangle (p i) (p a) (p b) ∧ Triangle (p j) (p a) (p b)

/-- A singleton moving fragment needs at most two neighbours. -/
def Hinges (bond : I → I → Prop) (p : I → V) : Prop :=
  ∀ g ∈ candidates bond p, g ≠ 1 →
    ∃ i j a b, g i ≠ i ∧ g j ≠ i ∧ j ≠ i ∧
      (∀ l, bond i l ∨ bond l i → l = a ∨ l = b) ∧
      Triangle (p i) (p a) (p b) ∧ Triangle (p j) (p a) (p b)

theorem Hinges.blocks (H : Hinges bond p) : BlockHinges bond p := by
  intro g hg ne
  obtain ⟨i,j,a,b,gi,gj,ji,boundary,ti,tj⟩ := H g hg ne
  refine ⟨{i},i,j,a,b,rfl,ji,iff_of_false gi gj,?_,ti,tj⟩
  rintro x (rfl : x = i) y _ e
  exact boundary y e

/-- Displace the selected fragment rigidly, preserving every directed
edge, all same-side distances and the positions outside the fragment. -/
theorem move_block (lock : Locked bond p q) {S : Set I} {i j a b : I}
    (hi : i ∈ S) (hj : j ∉ S)
    (boundary : ∀ x ∈ S, ∀ y ∉ S, bond x y ∨ bond y x → y = a ∨ y = b)
    (ti : Triangle (q i) (q a) (q b)) (tj : Triangle (q j) (q a) (q b)) :
    ∃ᶠ r in 𝓝 q, Locked bond p r ∧ (∀ x ∉ S, r x = q x) ∧
      (∀ x y, (x ∈ S ↔ y ∈ S) → table r (x,y) = table q (x,y)) ∧
      table r (i,j) ≠ table q (i,j) := by
  classical
  let put (f : V → V) (x : I) := if x ∈ S then f (q x) else q x
  have cont : Continuous put := by
    apply continuous_pi
    intro x
    by_cases hx : x ∈ S
    · simpa only [put,if_pos hx] using (continuous_apply (q x) : Continuous fun f : V → V => f (q x))
    simp only [put,if_neg hx]
    exact continuous_const
  have lim : Tendsto put (𝓝 id) (𝓝 q) := by
    have z : put id = q := by funext x; simp [put]
    simpa only [z] using (cont.tendsto id)
  apply lim.frequently
  apply (block_turn ti tj).mono
  rintro f ⟨fa,fb,iso,changed⟩
  have same (x y : I) (h : x ∈ S ↔ y ∈ S) :
      table (put f) (x,y) = table q (x,y) := by
    by_cases hy : y ∈ S
    · simpa only [table,put,if_pos hy,if_pos (h.mpr hy)] using iso (q x) (q y)
    simp [table,put,hy,mt h.mp hy]
  have cross (x : I) (hx : x ∈ S) (y : I) (hy : y ∉ S) (e : bond x y ∨ bond y x) :
      table (put f) (x,y) = table q (x,y) := by
    have fixed : f (q y) = q y := by
      rcases boundary x hx y hy e with rfl|rfl
      · exact fa
      exact fb
    simpa only [table,put,if_pos hx,if_neg hy,fixed] using iso (q x) (q y)
  refine ⟨?_,fun x hx => if_neg hx,same,?_⟩
  · intro x y e
    rw [← lock x y e]
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · exact same x y (iff_of_true hx hy)
      exact cross x hx y hy (.inl e)
    by_cases hy : y ∈ S
    · simpa only [table,norm_sub_rev (put f y) (put f x),norm_sub_rev (q y) (q x)]
        using cross y hy x hx (.inr e)
    exact same x y (iff_of_false hx hy)
  simpa only [table,put,if_pos hi,if_neg hj] using changed

variable [Fintype I]

private theorem keep_broken (q : I → V) :
    ∀ᶠ r in 𝓝 q, ∀ g, ¬ Preserved (table q) g → ¬ Preserved (table r) g := by
  classical
  rw [eventually_all]
  intro g
  by_cases eq : Preserved (table q) g
  · exact Eventually.of_forall fun _ h => (h eq).elim
  obtain ⟨i,h⟩ := not_forall.mp eq
  obtain ⟨j,ne⟩ := not_forall.mp h
  have keep : ∀ᶠ r in 𝓝 q, table r (g i,g j) ≠ table r (i,j) :=
    (isClosed_eq ((continuous_apply (g i,g j)).comp continuous_table)
      ((continuous_apply (i,j)).comp continuous_table)).isOpen_compl.mem_nhds ne
  exact keep.mono fun _ u _ e => u (e i j)

/-- Every nonidentity candidate fails on the same exact-length probe.
The probe may be chosen arbitrarily close to the central placement. -/
theorem BlockHinges.separate (H : BlockHinges bond p) (hp : Function.Injective p) :
    ∃ᶠ q in 𝓝 p, Locked bond p q ∧ Function.Injective q ∧ table q ∈ cell (table p) ∧
      ∀ g ∈ candidates bond p, Preserved (table q) g → g = 1 := by
  classical
  have event : ∀ᶠ r in 𝓝 p, table r ∈ cell (table p) :=
    (continuous_table.tendsto p).eventually ((cell_open (table p)).mem_nhds (center (table p)))
  rw [frequently_iff]
  intro U h
  obtain ⟨W,sub,op,mem⟩ := mem_nhds_iff.mp (inter_mem h event)
  let valid (q : I → V) := q ∈ W ∧ Locked bond p q ∧ Function.Injective q ∧
    ∀ i j k, Triangle (p i) (p j) (p k) → Triangle (q i) (q j) (q k)
  let test (q : I → V) (g : Perm I) := g ∈ candidates bond p → Preserved (table q) g → g = 1
  have init : ∃ q, valid q := ⟨p,mem,fun _ _ _ => rfl,hp,fun _ _ _ t => t⟩
  obtain ⟨q,⟨inside,lock,inj,_⟩,all⟩ := fulfill valid test init (by
    rintro q ⟨inside,lock,inj,tris⟩ g bad
    change ¬ (g ∈ candidates bond p → Preserved (table q) g → g = 1) at bad
    simp only [Classical.not_imp] at bad
    obtain ⟨hg,eq,ne⟩ := bad
    obtain ⟨S,i,j,a,b,hi,hj,side,boundary,ti,tj⟩ := H g hg ne
    have near : ∀ᶠ r in 𝓝 q, r ∈ W := op.mem_nhds inside
    obtain ⟨r,⟨len,_,same,moved⟩,ru,ri,keep,old⟩ := ((move_block lock hi hj boundary
      (tris _ _ _ ti) (tris _ _ _ tj)).and_eventually
        (near.and ((keep_injective inj).and ((keep_triangles q).and (keep_broken q))))).exists
    refine ⟨r,⟨ru,len,ri,fun x y z t => keep _ _ _ (tris x y z t)⟩,?_,?_⟩
    · intro k ok hk kr
      exact ok hk (Classical.byContradiction fun no => old k no kr)
    intro _ er
    exact (moved ((er i j).symm.trans ((same _ _ side).trans (eq i j)))).elim)
  exact ⟨q,(sub inside).1,lock,inj,(sub inside).2,all⟩

theorem Hinges.separate (H : Hinges bond p) (hp : Function.Injective p) :
    ∃ᶠ q in 𝓝 p, Locked bond p q ∧ Function.Injective q ∧ table q ∈ cell (table p) ∧
      ∀ g ∈ candidates bond p, Preserved (table q) g → g = 1 :=
  H.blocks.separate hp

assert_kernel_only Hinges.blocks
assert_kernel_only move_block
assert_kernel_only BlockHinges.separate
assert_kernel_only Hinges.separate

end TetraStereo.Combinatorics.RingBoundary.Network

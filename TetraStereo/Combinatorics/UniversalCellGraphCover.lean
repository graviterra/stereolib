import TetraStereo.KernelOnly
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Set.Card

/-!
# The component graph of a finite cover

Two pieces are adjacent if one meets the closure of the other.
A point absent from both pieces is insufficient. No closeness, openness,
compactness or local connectedness hypothesis is imposed on their union.

The labels reached after k rounds suffice for a list of length k.
In the complement no piece touches any reached piece. Since there
are finitely many pieces, this separates the two unions even in the
presence of missing limit points.
-/

namespace TetraStereo.Combinatorics.Universal.Cell.Cover

open Set

variable {X ι : Type} [TopologicalSpace X]

def Contact (S T : Set X) : Prop :=
  (S ∩ closure T).Nonempty ∨ (T ∩ closure S).Nonempty

private theorem contact_union {S T : Set X}
    (hs : IsPreconnected S) (ht : IsPreconnected T)
    (h : (S ∩ closure T).Nonempty) : IsPreconnected (S ∪ T) := by
  obtain ⟨z,hz,hl⟩ := h
  have hi := ht.subset_closure (subset_insert z T) (insert_subset hl subset_closure)
  have hu := hs.union z hz (mem_insert z T) hi
  rwa [union_insert,insert_eq_of_mem (mem_union_left _ hz)] at hu

theorem Contact.union {S T : Set X} (h : Contact S T)
    (hs : IsPreconnected S) (ht : IsPreconnected T) : IsPreconnected (S ∪ T) := by
  rcases h with h|h
  · exact contact_union hs ht h
  rw [union_comm]
  exact contact_union ht hs h

variable (L : List ι) (S : ι → Set X) (x : X)

def wave : ℕ → Set ι
  | 0 => {i | i ∈ L ∧ x ∈ S i}
  | n+1 => {i | i ∈ L ∧ (x ∈ S i ∨ ∃ j ∈ wave n, Contact (S j) (S i))}

theorem wave_mem (n : ℕ) {i : ι} (hi : i ∈ wave L S x n) : i ∈ L := by
  cases n <;> exact hi.1

theorem wave_mono (n : ℕ) : wave L S x n ⊆ wave L S x (n+1) := by
  induction n with
  | zero => exact fun _ hi => ⟨hi.1,Or.inl hi.2⟩
  | succ n ih =>
    rintro i ⟨hi,hx|⟨j,hj,hc⟩⟩
    · exact ⟨hi,Or.inl hx⟩
    exact ⟨hi,Or.inr ⟨j,ih hj,hc⟩⟩

private theorem wave_finite (n : ℕ) : (wave L S x n).Finite :=
  (List.finite_toSet L).subset (fun _ h => wave_mem L S x n h)

/-- Every round before stabilization recruits at least one new label. -/
theorem stable : wave L S x L.length = wave L S x (L.length+1) := by
  classical
  have grows (n : ℕ) : wave L S x n = wave L S x (n+1) ∨ n < (wave L S x (n+1)).ncard := by
    induction n with
    | zero =>
      rcases (wave_mono L S x 0).eq_or_ssubset with h|h
      · exact Or.inl h
      exact Or.inr (lt_of_le_of_lt (Nat.zero_le _) (ncard_lt_ncard h (wave_finite ..)))
    | succ n ih =>
      rcases ih with h|h
      · left
        exact congrArg (fun t : Set ι =>
          {i | i ∈ L ∧ (x ∈ S i ∨ ∃ j ∈ t, Contact (S j) (S i))}) h
      rcases (wave_mono L S x (n+1)).eq_or_ssubset with he|hs
      · exact Or.inl he
      exact Or.inr (lt_of_le_of_lt h (ncard_lt_ncard hs (wave_finite ..)))
  apply (grows L.length).resolve_right
  have sub : wave L S x (L.length+1) ⊆ (L.toFinset : Set ι) :=
    fun _ hi => List.mem_toFinset.mpr (wave_mem L S x _ hi)
  have h := ncard_le_ncard sub L.toFinset.finite_toSet
  rw [ncard_coe_finset] at h
  exact (h.trans (List.toFinset_card_le L)).not_gt

local notation "K" => (⋃ i ∈ L, S i)
local notation "A" => wave L S x L.length

/-- Each reached piece lies wholly inside the component of the source. -/
theorem wave_sound (hp : ∀ i ∈ L, IsPreconnected (S i))
    (n : ℕ) {i : ι} (hi : i ∈ wave L S x n) : S i ⊆ connectedComponentIn K x := by
  have sub (j : ι) (hj : j ∈ L) : S j ⊆ K := subset_biUnion_of_mem hj
  induction n generalizing i with
  | zero => exact (hp _ hi.1).subset_connectedComponentIn hi.2 (sub _ hi.1)
  | succ n ih =>
    obtain ⟨hl,hx|⟨j,hj,hc⟩⟩ := hi
    · exact (hp _ hl).subset_connectedComponentIn hx (sub _ hl)
    have hjl := wave_mem L S x n hj
    have pre := hc.union (hp _ hjl) (hp _ hl)
    have hjn : (S j).Nonempty := by
      rcases hc with ⟨z,hz,_⟩|⟨z,_,hz⟩
      · exact ⟨z,hz⟩
      obtain ⟨w,_,hw⟩ := mem_closure_iff.mp hz univ isOpen_univ (mem_univ _)
      exact ⟨w,hw⟩
    obtain ⟨z,hz⟩ := hjn
    rw [connectedComponentIn_eq (ih hj hz)]
    exact subset_union_right.trans (pre.subset_connectedComponentIn
      (Or.inl hz) (union_subset (sub _ hjl) (sub _ hl)))

private theorem seed {i : ι} (hi : i ∈ L) (hx : x ∈ S i) : i ∈ A := by
  have h : ∀ n, i ∈ wave L S x n := by
    intro n
    cases n
    · exact ⟨hi,hx⟩
    exact ⟨hi,Or.inl hx⟩
  exact h _

/-- The stable frontier is relatively clopen in the covered set. -/
theorem wave_complete : connectedComponentIn K x ⊆ ⋃ i ∈ A, S i := by
  let B := {i | i ∈ L ∧ i ∉ A}
  let U := ⋃ i ∈ A, S i
  let V := ⋃ i ∈ B, S i
  have hf : B.Finite := (List.finite_toSet L).subset fun _ hi => hi.1
  have sep (i) (hi : i ∈ A) (j) (hj : j ∈ B) : ¬ Contact (S i) (S j) := by
    intro h
    apply hj.2
    rw [stable]
    exact ⟨hj.1,Or.inr ⟨i,hi,h⟩⟩
  have cov : K ⊆ U ∪ V := by
    intro z hz
    obtain ⟨i,hi,hs⟩ := mem_iUnion₂.mp hz
    by_cases h : i ∈ A
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,h,hs⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨i,⟨hi,h⟩,hs⟩)
  have left : U ⊆ (closure V)ᶜ := by
    intro z hz hv
    obtain ⟨i,hi,hs⟩ := mem_iUnion₂.mp hz
    rw [show closure V = _ from hf.closure_biUnion S] at hv
    obtain ⟨j,hj,ht⟩ := mem_iUnion₂.mp hv
    exact sep i hi j hj (Or.inl ⟨z,hs,ht⟩)
  have right : V ⊆ (closure U)ᶜ := by
    intro z hz hu
    obtain ⟨j,hj,ht⟩ := mem_iUnion₂.mp hz
    rw [show closure U = _ from (wave_finite L S x L.length).closure_biUnion S] at hu
    obtain ⟨i,hi,hs⟩ := mem_iUnion₂.mp hu
    exact sep i hi j hj (Or.inr ⟨z,ht,hs⟩)
  intro y hy
  have hx := connectedComponentIn_nonempty_iff.mp (show (connectedComponentIn K x).Nonempty from ⟨y,hy⟩)
  have hxU : x ∈ U := by
    obtain ⟨i,hi,hs⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,seed L S x hi hs,hs⟩
  rcases cov (connectedComponentIn_subset _ _ hy) with h|h
  · exact h
  obtain ⟨z,hz,hv,hu⟩ := (isPreconnected_connectedComponentIn (F := K) (x := x))
    (closure V)ᶜ (closure U)ᶜ isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl
    ((connectedComponentIn_subset _ _).trans (cov.trans (union_subset_union left right)))
    ⟨x,mem_connectedComponentIn hx,left hxU⟩ ⟨y,hy,right h⟩
  exact ((cov (connectedComponentIn_subset _ _ hz)).elim
    (fun a => hu (subset_closure a)) (fun b => hv (subset_closure b))).elim

theorem component_eq (hp : ∀ i ∈ L, IsPreconnected (S i)) :
    connectedComponentIn K x = ⋃ i ∈ A, S i :=
  (wave_complete L S x).antisymm (iUnion₂_subset fun _ hi => wave_sound L S x hp _ hi)

assert_kernel_only Contact.union
assert_kernel_only stable
assert_kernel_only wave_sound
assert_kernel_only wave_complete
assert_kernel_only component_eq

end TetraStereo.Combinatorics.Universal.Cell.Cover

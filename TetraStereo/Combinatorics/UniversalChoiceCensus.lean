import TetraStereo.Combinatorics.UniversalChoicePieces

/-! # A computable transversal of all path components

The finite cover need not be disjoint. Remove a record precisely when
its component meets one already retained. This test compares paths, not
coordinate strings. It works with duplicate names and unbounded domains.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}
variable [DecidableEq α] {xs : List α} {f : Formula α} {r s : Record α}

def overlaps (xs : List α) (f : Formula α) (r s : Record α) :=
  decideSat xs ((block xs f r).and (block xs f s))

def prune (xs : List α) (f : Formula α) : List (Record α) → List (Record α)
  | [] => []
  | r :: rs =>
    let tail := prune xs f rs
    if tail.any (overlaps xs f r) then tail else r :: tail

def census (xs : List α) (f : Formula α) := prune xs f (samples xs f)

theorem prune_sub (xs : List α) (f : Formula α) (rs : List (Record α)) :
    prune xs f rs ⊆ rs := by
  induction rs with
  | nil => exact List.Subset.refl _
  | cons r rs ih =>
    rw [prune]
    split
    · exact ih.trans (List.subset_cons_of_subset _ (List.Subset.refl _))
    exact List.cons_subset_cons _ ih

theorem prune_keeps (xs : List α) (f : Formula α) {rs : List (Record α)} (hr : r ∈ rs) :
    r ∈ prune xs f rs ∨ ∃ s ∈ prune xs f rs, overlaps xs f r s = true := by
  induction rs with
  | nil => contradiction
  | cons a as ih =>
    rw [prune]
    rcases List.mem_cons.mp hr with rfl | h
    · split
      · rename_i h
        exact Or.inr (List.any_eq_true.mp h)
      exact Or.inl List.mem_cons_self
    split
    · exact ih h
    rcases ih h with m | ⟨s,m,e⟩
    · exact Or.inl (List.mem_cons_of_mem _ m)
    exact Or.inr ⟨s,List.mem_cons_of_mem _ m,e⟩

theorem prune_pairwise (xs : List α) (f : Formula α) (rs : List (Record α)) :
    (prune xs f rs).Pairwise (fun r s => overlaps xs f r s ≠ true) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    rw [prune]
    split
    · exact ih
    rename_i h
    exact .cons (fun s hs e => h (List.any_eq_true.mpr ⟨s,hs,e⟩)) ih

theorem census_sound (full : ∀ i, i ∈ xs) (hr : r ∈ census xs f) :
    verify xs f r = true := samples_sound full (prune_sub xs f _ hr)

theorem overlaps_iff (full : ∀ i, i ∈ xs) (f : Formula α) (r s : Record α) :
    overlaps xs f r s = true ↔ ∃ x, (block xs f r).Holds x ∧ (block xs f s).Holds x :=
  decideSat_iff _ _ full

variable [Fintype α]

theorem block_transport (full : ∀ i, i ∈ xs)
    (hr : verify xs f r = true) (hs : verify xs f s = true)
    (h : overlaps xs f r s = true) {y : α → ℝ} (hy : (block xs f r).Holds y) :
    (block xs f s).Holds y := by
  obtain ⟨tr,x,hx,hfx⟩ := (verify_iff full _ _).mp hr
  obtain ⟨ts,z,hz,hfz⟩ := (verify_iff full _ _).mp hs
  obtain ⟨w,h1,h2⟩ := (overlaps_iff full _ _ _).mp h
  have a := (block_iff full tr hx hfx w).mp h1
  have b := (block_iff full ts hz hfz w).mp h2
  exact (block_iff full ts hz hfz y).mpr
    (b.trans (a.symm.trans ((block_iff full tr hx hfx y).mp hy)))

theorem census_covers (full : ∀ i, i ∈ xs) {y : α → ℝ} (hy : f.Holds y) :
    ∃ r ∈ census xs f, (block xs f r).Holds y := by
  obtain ⟨r,hr,hry⟩ := samples_cover full hy
  rcases prune_keeps xs f hr with h | ⟨s,hs,e⟩
  · exact ⟨r,h,hry⟩
  exact ⟨s,hs,block_transport full (samples_sound full hr) (census_sound full hs) e hry⟩

private theorem ordered {l : List β} {R : β → β → Prop} (pw : l.Pairwise R)
    {a b : β} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) : R a b ∨ R b a := by
  induction pw with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha1
    · exact .inl (h _ (List.mem_of_ne_of_mem ne.symm hb))
    rcases List.mem_cons.mp hb with rfl | hb1
    · exact .inr (h _ ha1)
    exact ih ha1 hb1

theorem census_nodup (full : ∀ i, i ∈ xs) (f : Formula α) : (census xs f).Nodup := by
  apply (show (census xs f).Pairwise (fun r s => overlaps xs f r s ≠ true) from
    prune_pairwise ..).imp_of_mem
  intro r s hr _ ne eq
  subst s
  obtain ⟨tags,x,hx,hf⟩ := (verify_iff full _ _).mp (census_sound full hr)
  have b := (block_iff full tags hx hf x).mpr (JoinedIn.refl hf)
  exact ne ((overlaps_iff full _ _ _).mpr ⟨x,b,b⟩)

theorem census_partition (full : ∀ i, i ∈ xs) (f : Formula α) (y : α → ℝ) :
    f.Holds y ↔ ∃! r, r ∈ census xs f ∧ (block xs f r).Holds y := by
  constructor
  · intro hy
    obtain ⟨r,hr,hry⟩ := census_covers full hy
    refine ⟨r,⟨hr,hry⟩,?_⟩
    rintro s ⟨hs,hsy⟩
    by_contra ne
    rcases ordered (prune_pairwise xs f (samples xs f)) hs hr ne with a|a
    · exact a ((overlaps_iff full _ _ _).mpr ⟨y,hsy,hry⟩)
    exact a ((overlaps_iff full _ _ _).mpr ⟨y,hry,hsy⟩)
  rintro ⟨r,⟨hr,hry⟩,_⟩
  obtain ⟨tags,x,hx,hf⟩ := (verify_iff full _ _).mp (census_sound full hr)
  exact ((block_iff full tags hx hf y).mp hry).target_mem

assert_kernel_only prune_sub
assert_kernel_only prune_keeps
assert_kernel_only prune_pairwise
assert_kernel_only census_sound
assert_kernel_only overlaps_iff
assert_kernel_only block_transport
assert_kernel_only census_covers
assert_kernel_only census_nodup
assert_kernel_only census_partition
end TetraStereo.Combinatorics.Universal.Choice

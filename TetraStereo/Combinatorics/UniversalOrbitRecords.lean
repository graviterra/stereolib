import TetraStereo.Combinatorics.UniversalChoiceCensus

/-!
# Quotienting pinned real records by an executable equivalence test

A real-valued representative is used only in the proof. The comparison
itself is a joint satisfiability test on disjoint copies of the coordinates.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit
open Cell
variable {α β : Type}

noncomputable def point (r : Record α) : α → ℝ := by
  classical
  exact if h : ∃ x, States r x then h.choose else 0

def copies (xs : List α) : List (α ⊕ α) := xs.map Sum.inl ++ xs.map Sum.inr

def pins (R : Formula (α ⊕ α)) (r s : Record α) :=
  ((bindings r).rename Sum.inl).and (((bindings s).rename Sum.inr).and R)

def pairTest [DecidableEq α] (xs : List α) (R : Formula (α ⊕ α)) (r s : Record α) :=
  decideSat (copies xs) (pins R r s)

def trim (test : α → α → Bool) : List α → List α
  | [] => []
  | r::rs =>
    let tail := trim test rs
    if tail.any (test r) then tail else r::tail

theorem trim_sub (test : α → α → Bool) (rs : List α) : trim test rs ⊆ rs := by
  induction rs with
  | nil => exact List.Subset.refl _
  | cons r rs ih =>
    rw [trim]
    split
    · exact ih.trans (List.subset_cons_of_subset _ (List.Subset.refl _))
    exact List.cons_subset_cons _ ih

theorem trim_exact (test : α → α → Bool) (code : α → β) (rs : List α)
    (correct : ∀ r ∈ rs, ∀ s ∈ rs, test r s = true ↔ code r = code s) :
    ((trim test rs).map code).Nodup ∧ ∀ b, b ∈ (trim test rs).map code ↔ b ∈ rs.map code := by
  induction rs with
  | nil => exact ⟨.nil,fun _ => Iff.rfl⟩
  | cons r rs ih =>
    obtain ⟨nd,all⟩ := ih (fun s hs t ht =>
      correct s (List.mem_cons_of_mem _ hs) t (List.mem_cons_of_mem _ ht))
    have same : (trim test rs).any (test r) = true ↔ code r ∈ (trim test rs).map code := by
      rw [List.any_eq_true,List.mem_map]
      apply exists_congr
      intro s
      exact and_congr_right fun hs =>
        (correct r List.mem_cons_self s (List.mem_cons_of_mem _ (trim_sub test rs hs))).trans eq_comm
    rw [trim]
    split
    · rename_i hit
      refine ⟨nd,fun b => ?_⟩
      rw [List.map_cons,List.mem_cons,all]
      exact (or_iff_right_of_imp (fun e => e.symm ▸ (all _).mp (same.mp hit))).symm
    rename_i miss
    simp only [List.map_cons,List.nodup_cons,List.mem_cons]
    exact ⟨⟨mt same.mpr miss,nd⟩,fun b => or_congr Iff.rfl (all b)⟩

variable [DecidableEq α] {xs : List α} (full : ∀ i, i ∈ xs)
variable {r s : Record α} {f : Formula α}
include full

omit [DecidableEq α] in
theorem copies_full : ∀ i, i ∈ copies xs := by
  rintro (i|i) <;> simp [copies,full]

theorem point_spec (hr : verify xs f r = true) :
    States r (point r) ∧ f.Holds (point r) := by
  have hv := verified full hr
  have h : States r (point r) := by
    rw [point,dif_pos hv.1.exists]
    exact hv.1.exists.choose_spec
  exact ⟨h,hv.2 _ h⟩

theorem point_unique (hr : verify xs f r = true) {x} (h : States r x) : x = point r :=
  (verified full hr).1.unique h (point_spec full hr).1

theorem pairTest_iff (R : Formula (α ⊕ α)) (hr : verify xs f r = true)
    (hs : verify xs f s = true) :
    pairTest xs R r s = true ↔ R.Holds (Sum.elim (point r) (point s)) := by
  simp only [pairTest,decideSat_iff _ _ (copies_full full),Formula.Sat,pins,
    Formula.Holds,Formula.holds_rename,bindings_iff]
  constructor
  · rintro ⟨z,a,b,c⟩
    have he : z = Sum.elim (point r) (point s) := by
      funext i
      cases i with
      | inl i => exact congrFun (point_unique full hr a) i
      | inr i => exact congrFun (point_unique full hs b) i
    exact he ▸ c
  exact fun h => ⟨Sum.elim (point r) (point s),(point_spec full hr).1,
    (point_spec full hs).1,h⟩

assert_kernel_only trim_sub
assert_kernel_only trim_exact
assert_kernel_only copies_full
assert_kernel_only point_spec
assert_kernel_only point_unique
assert_kernel_only pairTest_iff
end TetraStereo.Combinatorics.Universal.Choice.Orbit

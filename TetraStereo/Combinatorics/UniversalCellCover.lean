import TetraStereo.Combinatorics.UniversalCellCoordinate

/-!
# An executable connected cover for every real fibre

Split only the spatial names. Project one target sign word, recursively
cover its footprint and lift each returned piece. The recursion decreases
the number of listed names even with duplicates. A single output list
works simultaneously for every real specialization of the parameters.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open Set Energy.ComponentCount

variable {α β : Type}

structure Covers (f : Formula (α ⊕ β)) (b : β → ℝ) (cs : List (Formula (α ⊕ β))) : Prop where
  sound : ∀ g ∈ cs, fibre g b ⊆ fibre f b
  pieces : ∀ g ∈ cs, IsPreconnected (fibre g b)
  complete : ∀ x ∈ fibre f b, ∃ g ∈ cs, x ∈ fibre g b

theorem Covers.union {f : Formula (α ⊕ β)} {b : β → ℝ} {cs : List (Formula (α ⊕ β))}
    (h : Covers f b cs) : (⋃ g ∈ cs, fibre g b) = fibre f b := by
  ext x
  simp only [mem_iUnion,exists_prop]
  exact ⟨fun ⟨g,hg,hx⟩ => h.sound g hg hx,h.complete x⟩

variable [DecidableEq α] [DecidableEq β] (r : β) (i : α) (f : Formula (α ⊕ β))

def expandCells (lower : Formula (Other i ⊕ β) → List (Formula (Other i ⊕ β))) :=
  let v := f.rename (front i)
  (words (tower v).length).flatMap fun w =>
    (lower (foot (.inr r) v w)).map (raised i f w)

omit [DecidableEq β] in
theorem front_val (b : β → ℝ) (x : α → ℝ) :
    (f.rename (front i)).Holds (Sum.elim x b ∘ back i) ↔ x ∈ fibre f b := by
  rw [Formula.holds_rename]
  have e : (Sum.elim x b ∘ back i) ∘ front i = Sum.elim x b := by funext j; simp
  rw [e]
  rfl

omit [DecidableEq α] [DecidableEq β] in
theorem back_val (b : β → ℝ) (x : α → ℝ) :
    above (Sum.elim (fun j : Other i => x j.val) b) (x i) = Sum.elim x b ∘ back i := by
  funext j
  rcases j with _ | (_|_) <;> rfl

theorem expandCells_spec (lower : Formula (Other i ⊕ β) → List (Formula (Other i ⊕ β)))
    (b : β → ℝ) (ih : ∀ u, Covers u b (lower u)) :
    Covers f b (expandCells r i f lower) := by
  refine ⟨?_,?_,?_⟩
  · intro c hc x hx
    obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp hc
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hb,hs⟩ := (raised_iff ..).mp hx
    obtain ⟨t,ht,hs'⟩ := (foot_iff ..).mp ((ih _).sound g hg hb)
    exact (front_val i f b x).mp ((tower_iff _ (hs'.trans hs.symm)).mp ht)
  · intro c hc
    obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp hc
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hw
    exact raised_connected i f w g b ((ih _).pieces g hg) r ((ih _).sound g hg)
  intro x hx
  let v := f.rename (front i)
  let w := signs (tower v) (Sum.elim x b ∘ back i)
  have hb : (fun j : Other i => x j.val) ∈ fibre (foot (.inr r) v w) b := by
    apply (foot_iff ..).mpr
    refine ⟨x i,?_⟩
    rw [back_val]
    exact ⟨(front_val ..).mpr hx,rfl⟩
  obtain ⟨g,hg,hxg⟩ := (ih _).complete _ hb
  exact ⟨raised i f w g,List.mem_flatMap.mpr ⟨w,words_complete _ _,
    List.mem_map.mpr ⟨g,hg,rfl⟩⟩,(raised_iff ..).mpr ⟨hxg,rfl⟩⟩

def descend : ℕ → {ι : Type} → [DecidableEq ι] → List ι →
    Formula (ι ⊕ β) → List (Formula (ι ⊕ β))
  | 0, _, _, _, d => [d]
  | _+1, _, _, [], d => [d]
  | n+1, _, _, j::js, d =>
    expandCells r j d (descend n (remaining j js))

omit [DecidableEq α] [DecidableEq β] in
theorem trivial_cover (b : β → ℝ) (empty : ∀ j : α, j ∈ ([] : List α)) :
    Covers f b [f] := by
  refine ⟨by simp,?_,fun x hx => ⟨_,List.mem_singleton_self _,hx⟩⟩
  intro c _
  apply Set.Subsingleton.isPreconnected
  intro x _ y _
  funext j
  exact (List.not_mem_nil (empty j)).elim

theorem descend_spec (b : β → ℝ) (n : ℕ) (xs : List α) (hlen : xs.length ≤ n)
    (full : ∀ j, j ∈ xs) : Covers f b (descend r n xs f) := by
  induction n generalizing α with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst xs
    exact trivial_cover f b full
  | succ n ih =>
    cases xs with
    | nil => exact trivial_cover f b full
    | cons j js =>
      rw [descend]
      apply expandCells_spec
      intro u
      exact ih u (remaining j js) ((List.length_filterMap_le _ _).trans
        (Nat.le_of_succ_le_succ hlen)) (remaining_full j full)

def cover (xs : List α) (d : Formula (α ⊕ β)) := descend r xs.length xs d

theorem cover_spec (xs : List α) (b : β → ℝ) (full : ∀ j, j ∈ xs) :
    Covers f b (cover r xs f) := descend_spec r f b _ xs le_rfl full

assert_kernel_only Covers.union
assert_kernel_only expandCells_spec
assert_kernel_only descend_spec
assert_kernel_only cover_spec
end TetraStereo.Combinatorics.Universal.Cell

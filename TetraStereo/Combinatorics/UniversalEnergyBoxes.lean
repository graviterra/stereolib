import TetraStereo.Combinatorics.UniversalEnergyTopology

/-!
# Finite rational separators

A box is a finite list of strict rational bounds, possibly on only
some of the coordinates. Exterior is also strict. A face may belong
to neither open region. The certificate therefore includes a universal
coverage obligation on the feasible set.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open Set

structure Slice (α : Type) where
  i : α
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

abbrev Rect (α : Type) := List (Slice α)
abbrev Fence (α : Type) := List (Rect α)

variable {α : Type}

def Slice.inside (s : Slice α) (x : α → ℝ) := s.lo < x s.i ∧ x s.i < s.hi
def Slice.outside (s : Slice α) (x : α → ℝ) := x s.i < s.lo ∨ s.hi < x s.i
def inn (b : Rect α) (x : α → ℝ) := ∀ s ∈ b, s.inside x
def extn (b : Rect α) (x : α → ℝ) := ∃ s ∈ b, s.outside x
def left (f : Fence α) (x : α → ℝ) := ∃ b ∈ f, inn b x
def right (f : Fence α) (x : α → ℝ) := ∀ b ∈ f, extn b x

theorem exclusive (f : Fence α) (x : α → ℝ) (h : left f x) : ¬ right f x := by
  obtain ⟨b,hb,hi⟩ := h
  intro hr
  obtain ⟨s,hs,ho⟩ := hr b hb
  exact ho.elim (hi s hs).1.asymm (hi s hs).2.asymm

theorem open_all {ι X : Type} [TopologicalSpace X] (l : List ι) (P : ι → X → Prop)
    (h : ∀ i, IsOpen {x | P i x}) : IsOpen {x | ∀ i ∈ l, P i x} := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.forall_mem_cons]
    exact (h i).inter ih

theorem open_any {ι X : Type} [TopologicalSpace X] (l : List ι) (P : ι → X → Prop)
    (h : ∀ i, IsOpen {x | P i x}) : IsOpen {x | ∃ i ∈ l, P i x} := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    exact (h i).union ih

theorem open_inn (b : Rect α) : IsOpen {x | inn b x} :=
  open_all b Slice.inside fun s =>
    (isOpen_lt continuous_const (continuous_apply s.i)).inter
      (isOpen_lt (continuous_apply s.i) continuous_const)

theorem open_outside (s : Slice α) : IsOpen {x | s.outside x} :=
  (isOpen_lt (continuous_apply s.i) continuous_const).union
    (isOpen_lt continuous_const (continuous_apply s.i))

theorem open_left (f : Fence α) : IsOpen {x | left f x} :=
  open_any f inn open_inn

theorem open_right (f : Fence α) : IsOpen {x | right f x} :=
  open_all f extn fun b => open_any b Slice.outside open_outside

theorem exists_slice {x y : α → ℝ} (hne : x ≠ y) :
    ∃ s : Slice α, s.inside x ∧ s.outside y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  rcases lt_or_gt_of_ne hi with h|h
  · obtain ⟨a,ha⟩ := exists_rat_lt (x i)
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn h
    exact ⟨⟨i,a,b⟩,⟨ha,hb⟩,Or.inr hb'⟩
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn h
  obtain ⟨b,hb⟩ := exists_rat_gt (x i)
  exact ⟨⟨i,a,b⟩,⟨ha',hb⟩,Or.inl ha⟩

variable {A B : Set (α → ℝ)}

theorem exists_rect (hb : IsCompact B) {x : α → ℝ} (hx : x ∉ B) :
    ∃ b : Rect α, inn b x ∧ ∀ y ∈ B, extn b y := by
  let U := fun s : {s : Slice α // s.inside x} => {y | s.val.outside y}
  have hcover : B ⊆ ⋃ s, U s := by
    intro y hy
    obtain ⟨s,h,h'⟩ := exists_slice (show x ≠ y from fun e => hx (e.symm ▸ hy))
    exact mem_iUnion.mpr ⟨⟨s,h⟩,h'⟩
  obtain ⟨t,ht⟩ := hb.elim_finite_subcover U (fun s => open_outside s.val) hcover
  refine ⟨t.toList.map Subtype.val,?_,?_⟩
  · intro s hs
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
    exact u.property
  intro y hy
  obtain ⟨u,hu,h⟩ := mem_iUnion₂.mp (ht hy)
  exact ⟨u.val,List.mem_map.mpr ⟨u,Finset.mem_toList.mpr hu,rfl⟩,h⟩

theorem exists_fence (ha : IsCompact A) (hb : IsCompact B) (hd : Disjoint A B) :
    ∃ f : Fence α, (∀ x ∈ A, left f x) ∧ ∀ y ∈ B, right f y := by
  let U := fun b : {b : Rect α // ∀ y ∈ B, extn b y} => {x | inn b.val x}
  have hcover : A ⊆ ⋃ b, U b := by
    intro x hx
    obtain ⟨b,h,h'⟩ := exists_rect hb (Set.disjoint_left.mp hd hx)
    exact mem_iUnion.mpr ⟨⟨b,h'⟩,h⟩
  obtain ⟨t,ht⟩ := ha.elim_finite_subcover U (fun b => open_inn b.val) hcover
  refine ⟨t.toList.map Subtype.val,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,h⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨u.val,List.mem_map.mpr ⟨u,Finset.mem_toList.mpr hu,rfl⟩,h⟩
  intro y hy b h
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
  exact u.property y hy

assert_kernel_only exclusive
assert_kernel_only open_left
assert_kernel_only open_right
assert_kernel_only exists_fence
end TetraStereo.Combinatorics.Universal.Energy

import TetraStereo.Combinatorics.UniversalOrbitGeometrySign
import TetraStereo.Combinatorics.UniversalOrbitRecords
import Mathlib.Data.List.Sublists

/-!
# All clopen cuts of a domain given by a finite rational polynomial formula

One bit per path component suffices. Each cut is a formula in the
original variables. Every continuous nonvanishing real function has
the same sign pattern as one of them, even when the domain is neither
bounded nor closed.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
open Set

variable {α : Type}

/-- A formula represents +1 on its truth set and −1 elsewhere. -/
noncomputable def paint (q : Formula α) (x : α → ℝ) : ℝ := by
  classical
  exact if q.Holds x then 1 else -1

theorem paint_unit (q : Formula α) (x : α → ℝ) : paint q x = 1 ∨ paint q x = -1 := by
  unfold paint
  split <;> simp

theorem paint_positive (q : Formula α) (x : α → ℝ) : 0 < paint q x ↔ q.Holds x := by
  unfold paint
  split <;> simp_all

theorem paint_same (q : Formula α) (x y : α → ℝ) :
    paint q y = paint q x ↔ (q.Holds y ↔ q.Holds x) := by
  rw [← paint_positive,← paint_positive]
  rcases paint_unit q x with hx|hx <;> rcases paint_unit q y with hy|hy <;> norm_num [hx,hy]

theorem paint_flip (q : Formula α) (x y : α → ℝ) :
    paint q y = -paint q x ↔ (q.Holds y ↔ ¬q.Holds x) := by
  rw [← paint_positive,← paint_positive]
  rcases paint_unit q x with hx|hx <;> rcases paint_unit q y with hy|hy <;> norm_num [hx,hy]

variable {D : Set (α → ℝ)} {f : (α → ℝ) → ℝ} {x y : α → ℝ}

theorem same_sign (c : ContinuousOn f D) (nz : ∀ x ∈ D, f x ≠ 0)
    (p : JoinedIn D x y) (h : 0 < f x) : 0 < f y := by
  by_contra! ne
  have conn := (isPathConnected_pathComponentIn p.source_mem).isConnected.isPreconnected
  obtain ⟨z,hz,e⟩ := conn.intermediate_value p (mem_pathComponentIn_self p.source_mem)
    (c.mono pathComponentIn_subset) (show 0 ∈ Icc (f y) (f x) from ⟨ne,h.le⟩)
  exact nz z (pathComponentIn_subset hz) e

variable [DecidableEq α] {xs : List α} {g q : Formula α}

def cuts (xs : List α) (g : Formula α) :=
  (census xs g).sublists.map fun rs => Formula.any rs (block xs g)

theorem cuts_length (xs : List α) (g : Formula α) :
    (cuts xs g).length = 2^(census xs g).length := by
  simp [cuts]

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem cut_path (hq : q ∈ cuts xs g) (p : JoinedIn (domain g) x y) (hx : q.Holds x) :
    q.Holds y := by
  obtain ⟨rs,sub,rfl⟩ := List.mem_map.mp hq
  obtain ⟨r,hr,h⟩ := (Formula.holds_any _ _ _).mp hx
  have mem := (List.mem_sublists.mp sub).subset hr
  obtain ⟨tags,z,hz,hg⟩ := (verify_iff full _ _).mp (census_sound full mem)
  exact (Formula.holds_any _ _ _).mpr ⟨r,hr,(block_iff full tags hz hg _).mpr
    (((block_iff full tags hz hg _).mp h).trans p)⟩

theorem cut_continuous [LocPathConnectedSpace (domain g)] (hq : q ∈ cuts xs g) :
    ContinuousOn (paint q) (domain g) := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_continuousAt]
  intro x
  apply (continuousAt_const (y := paint q x.val)).congr
  filter_upwards [(IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)] with y hy
  have p := (joinedIn_iff_joined x.property y.property).mpr hy
  exact (paint_same q y x).mpr ⟨cut_path full hq p,cut_path full hq p.symm⟩

theorem cuts_capture (c : ContinuousOn f (domain g)) (nz : ∀ x ∈ domain g, f x ≠ 0) :
    ∃ q ∈ cuts xs g, ∀ x ∈ domain g, q.Holds x ↔ 0 < f x := by
  classical
  let keep (r : Record α) := ∃ y, (block xs g r).Holds y ∧ 0 < f y
  let rs := (census xs g).filter (fun r => decide (keep r))
  have sub : rs ∈ (census xs g).sublists := List.mem_sublists.mpr List.filter_sublist
  refine ⟨_,List.mem_map.mpr ⟨rs,sub,rfl⟩,fun u hu => ?_⟩
  rw [Formula.holds_any]
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨mem,yes⟩ := List.mem_filter.mp hr
    obtain ⟨y,hy,hf⟩ := of_decide_eq_true yes
    obtain ⟨tags,z,hz,hg⟩ := (verify_iff full _ _).mp (census_sound full mem)
    exact same_sign c nz (((block_iff full tags hz hg _).mp hy).symm.trans
      ((block_iff full tags hz hg _).mp h)) hf
  intro pos
  obtain ⟨r,hr,h⟩ := census_covers full (f := g) hu
  exact ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true ⟨u,h,pos⟩⟩,h⟩

assert_kernel_only paint_unit
assert_kernel_only paint_positive
assert_kernel_only paint_same
assert_kernel_only paint_flip
assert_kernel_only same_sign
assert_kernel_only cuts_length
assert_kernel_only cut_path
assert_kernel_only cut_continuous
assert_kernel_only cuts_capture

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror

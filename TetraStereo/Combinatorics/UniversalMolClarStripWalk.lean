import TetraStereo.Combinatorics.UniversalMolClarStripTravel

/-! # The two sides of a cyclic walk at equality

When the total ascent of an integer labelling equals the gain between
two points, any simple forward walk between them contains all rising
steps and no falling step. A second labelling monotone in the same
directions and agreeing at the two ends must then be constant.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} {σ : Perm X} {s t : X} {Y : Finset X}

def Circuit (σ : Perm X) :=
  ∀ p : X → Prop, (∀ x, p (σ x) ↔ p x) → ∀ x y, p x ↔ p y

theorem Circuit.constant (one : Circuit σ) {V : Type*} (f : X → V)
    (h : ∀ x, f (σ x) = f x) (x y) : f x = f y :=
  (one (fun z => f z = f y) (fun z => by dsimp;rw [h]) x y).mpr rfl

inductive Walk (σ : Perm X) (s : X) : X → Finset X → Prop where
  | start : Walk σ s s ∅
  | push {v Y} (w : Walk σ s v Y) (n : v ∉ Y) : Walk σ s (σ v) (insert v Y)

theorem Walk.earlier (w : Walk σ s t Y) (x : X) (h : x ∈ Y) :
    ∃ Z, Walk σ s (σ x) Z := by
  induction w with
  | start => simp at h
  | push w n ih =>
    rcases mem_insert.mp h with rfl | h
    · exact ⟨_,.push w n⟩
    exact ih h

def delta (σ : Perm X) (u : X → ℤ) (x : X) := u (σ x) - u x

def rise (σ : Perm X) (u : X → ℤ) (x : X) := max (delta σ u x) 0

theorem Walk.telescope (w : Walk σ s t Y) (u : X → ℤ) :
    ∑ x ∈ Y, delta σ u x = u t - u s := by
  induction w with
  | start => simp
  | push _ n ih => rw [sum_insert n,ih];unfold delta;omega

variable [Fintype X]

theorem Circuit.route (one : Circuit σ) (s t) : ∃ Y, Walk σ s t Y := by
  let p (x) := ∃ U, Walk σ s x U
  have next (x) : p x → p (σ x) := by
    rintro ⟨Z,w⟩
    by_cases h : x ∈ Z
    · exact w.earlier x h
    exact ⟨_,.push w h⟩
  let U := univ.filter p
  have mem (x : X) : x ∈ U ↔ p x := by simp [U]
  have full : U.image σ = U := by
    apply eq_of_subset_of_card_le
    · intro y h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem _).mpr (next x ((mem _).mp hx))
    rw [card_image_of_injective _ σ.injective]
  refine (one p (fun x => ⟨?_,next x⟩) s t).mp ⟨_,.start⟩
  intro h
  have m := (mem _).mpr h
  rw [← full] at m
  obtain ⟨y,hy,eq⟩ := mem_image.mp m
  exact σ.injective eq ▸ (mem y).mp hy

def MonotoneOnRoute (σ : Perm X) (Y : Finset X) (u : X → ℤ) :=
  (∀ x ∈ Y, u x ≤ u (σ x)) ∧ (∀ x ∉ Y, u (σ x) ≤ u x)

theorem Walk.bound (w : Walk σ s t Y) (u : X → ℤ) :
    u t - u s ≤ ∑ x, rise σ u x := by
  rw [← w.telescope,← univ_inter Y,← sum_ite_mem]
  exact sum_le_sum fun x _ => by unfold rise;split <;> omega

theorem Walk.monotone (w : Walk σ s t Y) {u : X → ℤ}
    (tight : ∑ x, rise σ u x ≤ u t - u s) :
    MonotoneOnRoute σ Y u := by
  have eq := le_antisymm (w.bound u) tight
  rw [← w.telescope,← univ_inter Y,← sum_ite_mem] at eq
  have h := (sum_eq_sum_iff_of_le
    (fun x _ => show (if x ∈ Y then delta σ u x else 0) ≤ rise σ u x by
      unfold rise;split <;> omega)).mp eq
  constructor
  · intro x hx
    have a := h x (mem_univ _)
    rw [if_pos hx] at a
    unfold rise delta at a
    omega
  intro x hx
  have a := h x (mem_univ _)
  rw [if_neg hx] at a
  unfold rise delta at a
  omega

theorem Walk.settled (w : Walk σ s t Y) {v : X → ℤ}
    (h : MonotoneOnRoute σ Y v) (same : v t = v s) :
    ∀ x, v (σ x) = v x := by
  have total : ∑ x, delta σ v x = 0 := by
    unfold delta
    rw [sum_sub_distrib,Equiv.sum_comp σ v,sub_self]
  have inner : ∑ x ∈ Y, delta σ v x = 0 := by rw [w.telescope,same,sub_self]
  have outer := sum_sdiff (f := delta σ v) (subset_univ Y)
  rw [inner,add_zero,total] at outer
  intro x
  by_cases m : x ∈ Y
  · exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun y hy => sub_nonneg.mpr (h.1 y hy))).mp inner x m)
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonpos
    (fun y hy => sub_nonpos.mpr (h.2 y (mem_sdiff.mp hy).2))).mp outer x
      (mem_sdiff.mpr ⟨mem_univ _,m⟩))

assert_kernel_only Circuit.route
assert_kernel_only Walk.monotone
assert_kernel_only Walk.settled
end
end TetraStereo.Clar.Hex.Strip

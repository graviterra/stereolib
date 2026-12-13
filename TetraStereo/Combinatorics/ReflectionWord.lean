import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card
import TetraStereo.KernelOnly

/-! # Distinguishing ordered products on a path

For each position, suppose two parameter values change its factor while
preserving all later factors. Two binary words then give different product
functions whenever the words differ. This works in an arbitrary group.

On a path of distinct adjacent triangles with running intersection, each
triangle has a label absent from the entire suffix. The two-value condition
follows if the factor depends only on its triangle and varying that label
alone can change the factor.
-/

namespace TetraStereo.Combinatorics.ReflectionWord

variable {P G L C : Type*} [Group G] {r : ℕ}

/-- Multiply the selected factors in increasing index order. -/
def product : {n : ℕ} → (Fin n → P → G) → (Fin n → Bool) → P → G
  | 0, _, _, _ => 1
  | _ + 1, R, w, x =>
    (if w 0 then R 0 x else 1) * product (fun i => R i.succ) (fun i => w i.succ) x

/-- Earlier factors may vary freely between the two parameter values. -/
def Varies (R : Fin r → P → G) : Prop :=
  ∀ i, ∃ x y, R i x ≠ R i y ∧ ∀ j, i < j → R j x = R j y

theorem product_congr (R : Fin r → P → G) (w : Fin r → Bool) {x y : P}
    (h : ∀ i, R i x = R i y) : product R w x = product R w y := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [product, product, h 0]
    exact congrArg (_ * ·) (ih (fun i => R i.succ) (fun i => w i.succ) (fun i => h i.succ))

private theorem first_bit {g h s t : G} (hne : g ≠ h) (a b : Bool)
    (hx : (if a then g else 1) * s = (if b then g else 1) * t)
    (hy : (if a then h else 1) * s = (if b then h else 1) * t) : a = b := by
  cases a <;> cases b
  · rfl
  · simp only [Bool.false_eq_true, if_false, if_true, one_mul] at hx hy
    exact (hne (mul_right_cancel (hx.symm.trans hy))).elim
  · simp only [Bool.false_eq_true, if_false, if_true, one_mul] at hx hy
    exact (hne (mul_right_cancel (hx.trans hy.symm))).elim
  · rfl

/-- The parameter separating a pair of words may depend on the pair. -/
theorem product_injective (R : Fin r → P → G) (h : Varies R) :
    Function.Injective (product R) := by
  induction r with
  | zero =>
    intro a b _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro a b e
    let S : Fin n → P → G := fun i => R i.succ
    let u : Fin n → Bool := fun i => a i.succ
    let v : Fin n → Bool := fun i => b i.succ
    have eq (z : P) : (if a 0 then R 0 z else 1) * product S u z =
        (if b 0 then R 0 z else 1) * product S v z := congrFun e z
    obtain ⟨x, y, hne, later⟩ := h 0
    have fixed : ∀ i, S i x = S i y := fun i => later i.succ (Fin.succ_pos i)
    have ey := eq y
    rw [← product_congr S u fixed, ← product_congr S v fixed] at ey
    have first := first_bit hne (a 0) (b 0) (eq x) ey
    have tail : Varies S := by
      intro i
      obtain ⟨p, q, hpq, rest⟩ := h i.succ
      exact ⟨p, q, hpq, fun j hij => rest j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩
    have same : u = v := by
      apply ih S tail
      funext z
      have ez := eq z
      rw [first] at ez
      exact mul_left_cancel ez
    funext i
    exact Fin.cases first (fun j => congrFun same j) i

/-- The indices containing any one label form an interval. -/
def RunningIntersection (T : Fin r → Finset L) : Prop :=
  ∀ i j k, i < j → j < k → ∀ l ∈ T i, l ∈ T k → l ∈ T j

/-- Along a path of equally sized nonempty supports, the next support
already determines which labels can never reappear. -/
theorem departing_label (T : Fin r → Finset L) {d : ℕ} (hd : 0 < d)
    (size : ∀ i, (T i).card = d)
    (adj : ∀ i j : Fin r, j.val = i.val + 1 → T i ≠ T j)
    (run : RunningIntersection T) (i : Fin r) :
    ∃ l ∈ T i, ∀ k, i < k → l ∉ T k := by
  by_cases hn : i.val + 1 < r
  · let j : Fin r := ⟨i.val + 1, hn⟩
    have miss : ¬T i ⊆ T j := by
      intro sub
      exact adj i j rfl (Finset.eq_of_subset_of_card_le sub (by rw [size, size]))
    obtain ⟨l, hl, hj⟩ := Finset.not_subset.mp miss
    refine ⟨l, hl, ?_⟩
    intro k hik hk
    have next : j.val = i.val + 1 := rfl
    rcases (show j = k ∨ j < k by omega) with rfl | hjk
    · exact hj hk
    · exact hj (run i j k (by omega) hjk l hl hk)
  · obtain ⟨l, hl⟩ := Finset.card_pos.mp (show 0 < (T i).card by rw [size]; exact hd)
    exact ⟨l, hl, fun k hik => by omega⟩

/-- Equal coordinates on a support suffice to determine its factor. -/
def Supported (T : Fin r → Finset L) (coord : P → L → C) (R : Fin r → P → G) : Prop :=
  ∀ i x y, (∀ l ∈ T i, coord x l = coord y l) → R i x = R i y

/-- Each supporting coordinate can change the factor with all others fixed. -/
def Sensitive (T : Fin r → Finset L) (coord : P → L → C) (R : Fin r → P → G) : Prop :=
  ∀ i, ∀ l ∈ T i, ∃ x y, R i x ≠ R i y ∧ ∀ m, m ≠ l → coord x m = coord y m

omit [Group G] in
theorem varies_of_supports (T : Fin r → Finset L) (coord : P → L → C)
    (R : Fin r → P → G) (loc : Supported T coord R) (sens : Sensitive T coord R)
    (leave : ∀ i, ∃ l ∈ T i, ∀ k, i < k → l ∉ T k) : Varies R := by
  intro i
  obtain ⟨l, hl, gone⟩ := leave i
  obtain ⟨x, y, hne, fixed⟩ := sens i l hl
  refine ⟨x, y, hne, ?_⟩
  intro j hij
  apply loc j x y
  intro m hm
  exact fixed m (fun e => gone j hij (e ▸ hm))

/-- Specialization to triangle paths, including paths in branching trees. -/
theorem triangle_path_injective (T : Fin r → Finset L) (coord : P → L → C)
    (R : Fin r → P → G) (size : ∀ i, (T i).card = 3)
    (adj : ∀ i j : Fin r, j.val = i.val + 1 → T i ≠ T j)
    (run : RunningIntersection T) (loc : Supported T coord R) (sens : Sensitive T coord R) :
    Function.Injective (product R) :=
  product_injective R (varies_of_supports T coord R loc sens
    (departing_label T (by decide : 0 < 3) size adj run))

assert_kernel_only TetraStereo.Combinatorics.ReflectionWord.product_congr
assert_kernel_only TetraStereo.Combinatorics.ReflectionWord.product_injective
assert_kernel_only TetraStereo.Combinatorics.ReflectionWord.departing_label
assert_kernel_only TetraStereo.Combinatorics.ReflectionWord.varies_of_supports
assert_kernel_only TetraStereo.Combinatorics.ReflectionWord.triangle_path_injective

end TetraStereo.Combinatorics.ReflectionWord

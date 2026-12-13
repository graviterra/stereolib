import TetraStereo.Combinatorics.DiamondConvex

/-! # Chair exchanges in the diamond graph

On the two layers of sums zero and one, the signs in any walk alternate.
Three consecutive steps on different axes are half a hexagon. If the
other half is always present, any required step can be brought to the
front, even when the original walk backtracks.

In particular a connected, chair-closed set contains the entire slab
between any two of its points. The proof works in any finite dimension.
-/

namespace TetraStereo.Combinatorics.DiamondShuffle

variable {I : Type*} [DecidableEq I]

/-- Change coordinate `i` by `s`. -/
def step (x : I → ℤ) (s : ℤ) (i : I) : I → ℤ :=
  fun j => x j + if j = i then s else 0

private theorem undo (x : I → ℤ) (s : ℤ) (i : I) :
    step (step x s i) (-s) i = x := by
  funext j
  by_cases e : j = i <;> simp [step, e]

private theorem exchange (x : I → ℤ) (s : ℤ) (a b c : I) :
    step (step (step x s a) (-s) b) s c =
    step (step (step x s c) (-s) b) s a := by
  funext j
  simp only [step]
  omega

/-- The parameter `s` gives the sign of the first step.
The length counts edges and every vertex must be in `S`. -/
inductive Walk (S : Set (I → ℤ)) : (I → ℤ) → ℤ → (I → ℤ) → ℕ → Prop
  | nil {x s} : x ∈ S → Walk S x s x 0
  | cons {x s y n} (a : I) : x ∈ S → Walk S (step x s a) (-s) y n → Walk S x s y (n + 1)

/-- The two intermediate vertices on the complementary half of the chair. -/
def Chairs (S : Set (I → ℤ)) : Prop :=
  ∀ (x : I → ℤ) (s : ℤ) (a b c : I), s = 1 ∨ s = -1 →
    a ≠ b → b ≠ c → a ≠ c →
    x ∈ S → step x s a ∈ S → step (step x s a) (-s) b ∈ S →
    step (step (step x s a) (-s) b) s c ∈ S →
    step x s c ∈ S ∧ step (step x s c) (-s) b ∈ S

/-- The displacement requires at least one `s` step along `i`. -/
def Needs (x y : I → ℤ) (s : ℤ) (i : I) : Prop :=
  (s = 1 ∧ x i < y i) ∨ (s = -1 ∧ y i < x i)

variable {S : Set (I → ℤ)} {x y : I → ℤ} {s : ℤ} {i : I} {n : ℕ}

theorem Walk.start (w : Walk S x s y n) : x ∈ S := by
  cases w with
  | nil h => exact h
  | cons _ h _ => exact h

/-- Bring the requested step forward without increasing the length.
If a reverse step is in the way, cancel the pair and try again on a
strictly shorter walk. -/
theorem Chairs.pull (hc : Chairs S) (w : Walk S x s y n) (d : Needs x y s i) :
    ∃ m < n, Walk S (step x s i) (-s) y m := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases w with
    | nil => unfold Needs at d; omega
    | cons a hx w₁ =>
      by_cases hai : a = i
      · subst a
        exact ⟨_, Nat.lt_succ_self _, w₁⟩
      cases w₁ with
      | nil =>
        simp [Needs, step, Ne.symm hai] at d
      | @cons _ _ _ k b ha w₂ =>
        rw [neg_neg] at w₂
        by_cases hab : a = b
        · subst b
          rw [undo] at w₂
          obtain ⟨m, hm, wm⟩ := ih k (by omega) w₂ d
          exact ⟨m, by omega, wm⟩
        have d₂ : Needs (step (step x s a) (-s) b) y s i := by
          unfold Needs at d ⊢
          simp only [step, Ne.symm hai, if_false]
          split <;> omega
        obtain ⟨m, hm, wm⟩ := ih k (by omega) w₂ d₂
        by_cases hbi : b = i
        · subst b
          rw [show step (step (step x s a) (-s) i) s i = step x s a by
            simpa using undo (step x s a) (-s) i] at wm
          obtain ⟨l, hl, wl⟩ := ih (m + 1) (by omega) (Walk.cons a hx wm) d
          exact ⟨l, by omega, wl⟩
        have hs : s = 1 ∨ s = -1 := d.imp And.left And.left
        obtain ⟨hi, hib⟩ := hc x s a b i hs hab hbi hai hx ha w₂.start wm.start
        rw [exchange] at wm
        refine ⟨m + 2, by omega, Walk.cons b hi ?_⟩
        rw [neg_neg]
        exact Walk.cons a hib wm

open DiamondConvex (Slab Edge Between Convex box dist toward onShortest_iff
  dist_add_iff convex_iff_eq_box)

variable [Fintype I] {z t : I → ℤ}

/-- The sign prescribed at a point of the slab. -/
def dir (x : I → ℤ) : ℤ := 1 - 2 * ∑ j, x j

/-- Connectedness inside `S` by alternating unit steps. -/
def Connected (S : Set (I → ℤ)) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → ∃ n, Walk S x (dir x) y n

private theorem sum_step (x : I → ℤ) (s : ℤ) (i : I) :
    (∑ j, step x s i j) = (∑ j, x j) + s := by
  simp [step, Finset.sum_add_distrib]

/-- Every ambient edge is a prescribed step and switches the prescribed
sign. This links the alternating walk description to the slab metric. -/
theorem edge_step (e : Edge x t) :
    (∃ i, t = step x (dir x) i) ∧ dir t = -dir x := by
  obtain ⟨hx, ht, i, hi, hj⟩ := e
  have he : t = step x (t i - x i) i := by
    funext j
    by_cases h : j = i
    · subst j
      simp [step]
    · simp [step, h, hj j h]
  have he' : (∑ j, t j) = (∑ j, x j) + (t i - x i) :=
    (congrArg (fun p : I → ℤ => ∑ j, p j) he).trans (sum_step _ _ _)
  unfold Slab at hx ht
  have hg : t i - x i = dir x := by unfold dir; omega
  rw [hg] at he
  exact ⟨⟨i, he⟩, by unfold dir; omega⟩

/-- Every point of the ambient interval belongs to the same component.
It suffices to have one walk, with no assumption that it is shortest. -/
theorem Chairs.between (hc : Chairs S) (w : Walk S x (dir x) y n)
    (hx : Slab x) (hz : Slab z) (h : Between x z y) : z ∈ S := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : x = z
    · exact he ▸ w.start
    obtain ⟨t, e, ht⟩ := toward hx hz he
    obtain ⟨⟨i, rfl⟩, hs⟩ := edge_step e
    have hu : dir x = 1 ∨ dir x = -1 := by unfold Slab at hx; unfold dir; omega
    have hd : Needs x y (dir x) i := by
      have ha := ht i
      simp only [step, if_true] at ha
      have hb := h i
      unfold Needs
      omega
    obtain ⟨m, hm, wm⟩ := hc.pull w hd
    rw [← hs] at wm
    refine ih m hm wm e.2.1 ?_
    intro j
    have := ht j
    have := h j
    omega

theorem Chairs.convex (hc : Chairs S) (hs : ∀ a ∈ S, Slab a)
    (hconn : Connected S) : Convex S := by
  intro x y z hx hy h
  have hz : Slab z := by
    obtain ⟨_, _, _, w, _⟩ := h
    cases w with
    | nil h => exact h
    | cons e _ => exact e.1
  obtain ⟨_, w⟩ := hconn hx hy
  exact hc.between w (hs x hx) hz ((onShortest_iff (hs x hx) hz (hs y hy)).mp h)

/-- Local chair completion forces all independent coordinate bounds. -/
theorem Chairs.eq_box (hc : Chairs S) (hs : ∀ a ∈ S, Slab a)
    (hconn : Connected S) (hne : S.Nonempty) : S = box S :=
  (convex_iff_eq_box hs hne).mp (hc.convex hs hconn)

/-- An ambient shortest walk can be realized inside any convex set. -/
theorem shortest_in (h : Convex S) (hs : ∀ a ∈ S, Slab a) {x : I → ℤ}
    (hx : x ∈ S) (hy : y ∈ S) : Walk S x (dir x) y (dist x y) := by
  by_cases he : x = y
  · subst y
    simpa [dist] using (Walk.nil (s := dir x) hx)
  obtain ⟨t, e, ht⟩ := toward (hs x hx) (hs y hy) he
  have hm := h hx hy ((onShortest_iff e.1 e.2.1 (hs y hy)).mpr ht)
  have hd := dist_add_iff.mpr ht
  rw [e.dist_eq_one, Nat.add_comm] at hd
  obtain ⟨⟨i, hi⟩, hs'⟩ := edge_step e
  have w := shortest_in h hs hm hy
  rw [hs'] at w
  rw [hd, hi]
  rw [hi] at w
  exact Walk.cons i hx w
termination_by dist x y
decreasing_by
  have := e.dist_eq_one
  omega

/-- Both missing corners of a chair are between the original endpoints. -/
theorem chairs_of_convex (h : Convex S) (hs : ∀ a ∈ S, Slab a) : Chairs S := by
  intro x s a b c _ hab hbc hac hx ha _ hy
  have hc : Slab (step x s c) := by
    simpa [Slab, sum_step] using hs _ ha
  have hcb : Slab (step (step x s c) (-s) b) := by
    simpa [Slab, sum_step] using hs x hx
  constructor
  · refine h hx hy ((onShortest_iff (hs _ hx) hc (hs _ hy)).mpr ?_)
    intro j
    by_cases he : j = c
    · subst j
      simp only [step, Ne.symm hac, Ne.symm hbc, if_false, if_true]
      omega
    · rw [show step x s c j = x j by simp [step, he]]
      omega
  · refine h hx hy ((onShortest_iff (hs _ hx) hcb (hs _ hy)).mpr ?_)
    rw [exchange]
    intro j
    by_cases he : j = a
    · subst j
      simp only [step, hac, hab, if_false, if_true]
      omega
    · simp only [step, he, if_false]
      omega

/-- A local test for ambient geodesic convexity in the slab. -/
theorem convex_iff_connected_chairs (hs : ∀ a ∈ S, Slab a) :
    Convex S ↔ Connected S ∧ Chairs S := by
  constructor
  · exact fun h => ⟨fun _ _ hx hy => ⟨_, shortest_in h hs hx hy⟩, chairs_of_convex h hs⟩
  · exact fun h => h.2.convex hs h.1

theorem eq_box_iff_connected_chairs (hs : ∀ a ∈ S, Slab a) (hne : S.Nonempty) :
    S = box S ↔ Connected S ∧ Chairs S :=
  (convex_iff_eq_box hs hne).symm.trans (convex_iff_connected_chairs hs)

assert_kernel_only TetraStereo.Combinatorics.DiamondShuffle.Chairs.pull
assert_kernel_only TetraStereo.Combinatorics.DiamondShuffle.edge_step
assert_kernel_only TetraStereo.Combinatorics.DiamondShuffle.Chairs.between
assert_kernel_only TetraStereo.Combinatorics.DiamondShuffle.Chairs.convex
assert_kernel_only TetraStereo.Combinatorics.DiamondShuffle.Chairs.eq_box
assert_kernel_only TetraStereo.Combinatorics.DiamondShuffle.shortest_in
assert_kernel_only TetraStereo.Combinatorics.DiamondShuffle.chairs_of_convex
assert_kernel_only TetraStereo.Combinatorics.DiamondShuffle.convex_iff_connected_chairs
assert_kernel_only TetraStereo.Combinatorics.DiamondShuffle.eq_box_iff_connected_chairs

end TetraStereo.Combinatorics.DiamondShuffle

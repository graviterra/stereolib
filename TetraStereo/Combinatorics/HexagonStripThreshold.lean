import TetraStereo.Combinatorics.HexagonStripTransfer
import TetraStereo.Combinatorics.HexagonStripSmall
import TetraStereo.Combinatorics.HexagonReleaseEdges
import TetraStereo.Combinatorics.HexagonRealizeSmall

/-!
# The five-hand obstruction and a sharp geometric cost of releasing one hand

The prescribed five signs at the internal A sites are − + + + −.
All five force a collision. Each omitted sign permits an actual straight-edge
embedding of the strip. For either end omission, the best possible minimum
distance between distinct sites is exactly one ninth of a bond. The obstruction
and the optimal clearances use no conditions on the two terminal choices.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

variable {L : ℕ} {A X B : ℕ → V}

/-- Four consecutive turns of one sign force the net advance over five
bonds to be exactly one ninth of the central step. -/
theorem Ideal.four_advance (h : Ideal L A X B) (i : ℕ) (hi : i+5 ≤ L)
    (p : hand A X i = hand A X (i+1))
    (q : hand A X (i+1) = hand A X (i+2))
    (r : hand A X (i+2) = hand A X (i+3)) :
    A (i+5) - A i = (1/9 : ℝ) • step A (i+2) := by
  have hu := h.recurrence i (by omega)
  have hv := h.recurrence (i+1) (by omega)
  have hw := h.recurrence (i+2) (by omega)
  rw [if_pos p] at hu
  rw [if_pos q] at hv
  rw [if_pos r] at hw
  unfold step at hu hv hw ⊢
  linear_combination (norm := module) hu + (5/3:ℝ) • hv + hw

theorem Ideal.four_distance (h : Ideal L A X B) (i : ℕ) (hi : i+5 ≤ L)
    (p : hand A X i = hand A X (i+1))
    (q : hand A X (i+1) = hand A X (i+2))
    (r : hand A X (i+2) = hand A X (i+3)) :
    ‖A (i+5) - A i‖ = 1/9 := by
  have h1 : ‖step A (i+2)‖ ^ 2 = 1 := h.first.bond _ (by omega)
  have hn : ‖step A (i+2)‖ = 1 := by
    nlinarith only [h1, norm_nonneg (step A (i+2))]
  rw [h.four_advance i hi p q r, norm_smul, hn, mul_one, Real.norm_of_nonneg (by norm_num)]

/-- The simultaneous assignment fails even without contact cutoffs. -/
theorem five_impossible :
    ¬ ∃ A X B, Ideal 6 A X B ∧ Embedded 6 A X B ∧
      ∀ i : ℕ, i < 5 → hand A X i = decide (1 ≤ i ∧ i ≤ 3) := by
  rintro ⟨A,X,B,h,he,hh⟩
  have col := h.five_collision le_rfl (hh 0 (by decide)) (hh 1 (by decide))
    (hh 2 (by decide)) (hh 3 (by decide)) (hh 4 (by decide))
  exact he.middle_ne (by decide : 1 ≤ 6) (by decide : 5 ≤ 6) (by decide) col

/-- A minimum separation between any two distinct carbon sites. -/
def Clearance (L : ℕ) (A X B : ℕ → V) (ρ : ℝ) : Prop :=
  ∀ u v : Site L, u ≠ v → ρ ≤ ‖site A X B u - site A X B v‖

/-- Existence on the 21-site strip with one of the five requests omitted. -/
def AdmitsOmission (r : Fin 5) (ρ : ℝ) : Prop :=
  ∃ A X B, Ideal 6 A X B ∧ Embedded 6 A X B ∧ Clearance 6 A X B ρ ∧
    ∀ i : ℕ, i < 5 → i ≠ r.val → hand A X i = decide (1 ≤ i ∧ i ≤ 3)

private theorem upper_outer (r : Fin 5) (hr : r.val = 0 ∨ r.val = 4) {ρ : ℝ}
    (hadm : AdmitsOmission r ρ) : ρ ≤ 1/9 := by
  obtain ⟨A,X,B,h,he,hs,hh⟩ := hadm
  have h1 : hand A X 1 = true := hh 1 (by decide) (by omega)
  have h2 : hand A X 2 = true := hh 2 (by decide) (by omega)
  have h3 : hand A X 3 = true := hh 3 (by decide) (by omega)
  have forced (h0 : hand A X 0 = false) (h4 : hand A X 4 = false) : False :=
    he.middle_ne (by decide : 1 ≤ 6) (by decide : 5 ≤ 6) (by decide)
      (h.five_collision le_rfl h0 h1 h2 h3 h4)
  rcases hr with h0 | h4
  · have hz : hand A X 0 = true := by
      cases htx : hand A X 0 with
      | false => exact (forced htx (hh 4 (by decide) (by omega))).elim
      | true => rfl
    have dist : ‖A 5 - A 0‖ = 1/9 :=
      h.four_distance 0 (by decide) (hz.trans h1.symm) (h1.trans h2.symm) (h2.trans h3.symm)
    exact le_trans (hs (5,0) (0,0) (by decide)) dist.le
  · have hz : hand A X 4 = true := by
      cases htx : hand A X 4 with
      | false => exact (forced (hh 0 (by decide) (by omega)) htx).elim
      | true => rfl
    have dist : ‖A 6 - A 1‖ = 1/9 :=
      h.four_distance 1 (by decide) (h1.trans h2.symm) (h2.trans h3.symm) (h3.trans hz.symm)
    exact le_trans (hs (6,0) (1,0) (by decide)) dist.le

/-- Sharp individual separation thresholds for the five possible omissions. -/
theorem release_threshold (r : Fin 5) (ρ : ℝ) :
    AdmitsOmission r ρ ↔ ρ ≤ if r.val = 0 ∨ r.val = 4 then 1/9 else 1 := by
  split
  next hr =>
    refine ⟨upper_outer r hr, fun hρ => ?_⟩
    obtain ⟨h,hh⟩ := outer_metric r.val hr
    exact ⟨_,_,_,h,outer_embedding r.val hr h,
      fun u v hu => hρ.trans (outer_clear r.val hr u v hu), hh⟩
  next hr =>
    constructor
    · rintro ⟨A,X,B,h,_,hs,_⟩
      have hax := h.first.rung 0 (by decide)
      have h1 : ‖A 0 - X 0‖ = 1 := by
        nlinarith only [norm_nonneg (A 0 - X 0), hax]
      exact le_trans (hs (0,0) (0,1) (by decide)) h1.le
    · intro hρ
      obtain ⟨A,X,B,h,hs,hh⟩ := inner_release_separated r.val (by omega)
      exact ⟨A,X,B,h,h.embedding hs,fun _ _ hn => hρ.trans (h.all_separated hs hn), hh⟩

theorem all_omissions_iff (ρ : ℝ) :
    (∀ r, AdmitsOmission r ρ) ↔ ρ ≤ 1/9 := by
  constructor
  · intro h
    exact upper_outer 0 (by decide) (h 0)
  · intro h r
    apply (release_threshold r ρ).mpr
    split <;> linarith only [h]

/-- All five one-site releases are witnessed by spatial embeddings. -/
theorem five_releases : ∀ r : Fin 5, ∃ A X B, Ideal 6 A X B ∧ Embedded 6 A X B ∧
    ∀ i : ℕ, i < 5 → i ≠ r.val → hand A X i = decide (1 ≤ i ∧ i ≤ 3) := by
  intro r
  obtain ⟨A,X,B,h,he,_,hh⟩ := (all_omissions_iff (1/9)).mpr le_rfl r
  exact ⟨A,X,B,h,he,hh⟩

assert_kernel_only Ideal.four_advance
assert_kernel_only Ideal.four_distance
assert_kernel_only five_impossible
assert_kernel_only release_threshold
assert_kernel_only all_omissions_iff
assert_kernel_only five_releases

end TetraStereo.Combinatorics.HexagonStrip

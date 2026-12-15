import TetraStereo.Combinatorics.UniversalHingeClearanceEnergy
import TetraStereo.Combinatorics.UniversalHingeWidth

/-!
# Clearance of two triples with narrowly constrained cross-distances

Positive separation of the sites in each triple forces positive width
in the interval of squared distances between triples. The bound uses a
common balanced direction and applies even to repeated or collinear sites.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open Finset HexagonStrip

/-- Eliminate both one-norms and the common direction. Either one-norm
may initially vanish, since dimension alone does not rule this out. -/
theorem clearance_product {d w R A B v : ℝ} (hw : 0 ≤ w) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (active : 0 < A ∨ 0 < B)
    (left : d*A ≤ 4*R*v) (right : d*B ≤ 4*R*v)
    (energy : 4*v^2 ≤ w*A*B) : d ≤ 2*R*Real.sqrt w := by
  have rhs : 0 ≤ 2*R*Real.sqrt w := by positivity
  by_cases hd : 0 < d
  · have pos : 0 < 4*R*v := active.elim
      (fun p => (mul_pos hd p).trans_le left) (fun p => (mul_pos hd p).trans_le right)
    have nz : v ≠ 0 := by
      intro z
      rw [z,mul_zero] at pos
      exact lt_irrefl _ pos
    have ab : 0 < A*B := by
      have prod : 0 < w*(A*B) := by
        rw [← mul_assoc]
        exact (mul_pos (by norm_num) (sq_pos_of_ne_zero nz)).trans_le energy
      exact pos_of_mul_pos_right prod hw
    have both := mul_le_mul left right (mul_nonneg hd.le hB) ((mul_nonneg hd.le hA).trans left)
    apply le_of_sq_le_sq _ rhs
    rw [mul_pow,Real.sq_sqrt hw]
    apply le_of_mul_le_mul_right _ ab
    linarith only [both,mul_le_mul_of_nonneg_left energy (sq_nonneg R)]
  exact (le_of_not_gt hd).trans rhs

private theorem crossing_widths (p q : Fin 3 → V) (l u c R : ℝ)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (cap : u ≤ R^2)
    (bounds : ∀ i j, ‖p i-q j‖^2 ∈ Set.Icc l u)
    (sepP : ∀ i j, i ≠ j → c ≤ ‖p i-p j‖)
    (sepQ : ∀ i j, i ≠ j → c ≤ ‖q i-q j‖)
    (a b : Fin 3 → ℝ) (ha : ∑ i, a i = 0) (hb : ∑ j, b j = 0)
    (same : ∑ i, a i • p i = ∑ j, b j • q j) :
    (c^2-(u-l)) * (∑ i, |a i|) ≤ 4*R*‖∑ i, a i • p i‖ ∧
    (c^2-(u-l)) * (∑ j, |b j|) ≤ 4*R*‖∑ i, a i • p i‖ := by
  refine ⟨triangle_width p (q 0) l u c R hc hR cap (fun i => bounds i 0) sepP a ha,?_⟩
  rw [same]
  exact triangle_width q (p 0) l u c R hc hR cap
    (fun j => by rw [norm_sub_rev]; exact bounds 0 j) sepQ b hb

/-- When the squared separation exceeds the width, the dimension
certificate must involve both parts. -/
theorem crossing_active (p q : Fin 3 → V) (l u c R : ℝ)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (cap : u ≤ R^2)
    (bounds : ∀ i j, ‖p i-q j‖^2 ∈ Set.Icc l u)
    (sepP : ∀ i j, i ≠ j → c ≤ ‖p i-p j‖)
    (sepQ : ∀ i j, i ≠ j → c ≤ ‖q i-q j‖)
    (gap : u-l < c^2) :
    ∃ a b : Fin 3 → ℝ, (∑ i, a i = 0) ∧ (∑ j, b j = 0) ∧
      (∑ i, a i • p i = ∑ j, b j • q j) ∧ a ≠ 0 ∧ b ≠ 0 := by
  obtain ⟨a,b,ha,hb,same,active⟩ := crossing_weights p q
  obtain ⟨left,right⟩ := crossing_widths p q l u c R hc hR cap bounds sepP sepQ a b ha hb same
  have pos : 0 < 4*R*‖∑ i, a i • p i‖ := active.elim
    (fun g => (mul_pos (sub_pos.mpr gap) g).trans_le left)
    (fun g => (mul_pos (sub_pos.mpr gap) g).trans_le right)
  refine ⟨a,b,ha,hb,same,?_,?_⟩
  · intro z
    simp [z] at pos
  intro z
  rw [same] at pos
  simp [z] at pos

theorem biclique_clearance (p q : Fin 3 → V) (l u c R : ℝ)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (cap : u ≤ R^2)
    (bounds : ∀ i j, ‖p i-q j‖^2 ∈ Set.Icc l u)
    (sepP : ∀ i j, i ≠ j → c ≤ ‖p i-p j‖)
    (sepQ : ∀ i j, i ≠ j → c ≤ ‖q i-q j‖) :
    c^2 ≤ (u-l) + 2*R*Real.sqrt (u-l) := by
  obtain ⟨a,b,ha,hb,same,active⟩ := crossing_weights p q
  obtain ⟨left,right⟩ := crossing_widths p q l u c R hc hR cap bounds sepP sepQ a b ha hb same
  have hw := sub_nonneg.mpr ((bounds 0 0).1.trans (bounds 0 0).2)
  have bound := clearance_product hw hR (sum_nonneg fun i _ => abs_nonneg _)
    (sum_nonneg fun j _ => abs_nonneg _) active left right
    (mixed_energy p q l u bounds a b ha hb same)
  linarith only [bound]

/-- A unit bridge always has chord length at most two, even when the
prescribed cosine band extends beyond the physically meaningful range. -/
theorem biclique_bridge_clearance (p q : Fin 3 → V) (δ c : ℝ) (hc : 0 ≤ c)
    (links : ∀ i j, ∃ m, Five.Bridge (p i) (q j) m δ)
    (sepP : ∀ i j, i ≠ j → c ≤ ‖p i-p j‖)
    (sepQ : ∀ i j, i ≠ j → c ≤ ‖q i-q j‖) :
    c^2 ≤ 4*δ + 8*Real.sqrt δ := by
  let l := 8/3-2*δ
  let u := min (8/3+2*δ) 4
  have bounds (i j) : ‖p i-q j‖^2 ∈ Set.Icc l u := by
    obtain ⟨m,fit⟩ := links i j
    obtain ⟨lo,hi⟩ := (Five.bridge_range fit.1 fit.2.1).mp fit
    have two := norm_sub_le_norm_sub_add_norm_sub (p i) m (q j)
    rw [fit.1,norm_sub_rev m,fit.2.1] at two
    exact ⟨lo,le_min hi (by nlinarith [norm_nonneg (p i-q j)])⟩
  have cap : u ≤ 2^2 := (min_le_right _ _).trans (by norm_num)
  have d := biclique_clearance p q l u c 2 hc (by norm_num) cap bounds sepP sepQ
  have hw := sub_nonneg.mpr ((bounds 0 0).1.trans (bounds 0 0).2)
  have w : u-l ≤ 4*δ := by
    unfold u l
    linarith only [min_le_left (8/3+2*δ) 4]
  have hδ : 0 ≤ δ := by linarith only [hw,w]
  have root : Real.sqrt (u-l) ≤ 2*Real.sqrt δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hw,mul_pow,Real.sq_sqrt hδ]
    linarith only [w]
  linarith only [d,w,root]

assert_kernel_only clearance_product
assert_kernel_only crossing_active
assert_kernel_only biclique_clearance
assert_kernel_only biclique_bridge_clearance
end TetraStereo.Combinatorics.Universal.Hinge

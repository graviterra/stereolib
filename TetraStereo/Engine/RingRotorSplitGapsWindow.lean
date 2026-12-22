import TetraStereo.Engine.RingRotorSplitGapsPath

/-! # Exact eventual counts and convergence of both mass integrals concatenate -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

open Inverse
open Response.Clock
variable {K : ℕ → Curve} {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {α l h z v : ℝ} {j k : ℕ} {f : ℝ → ℝ}

structure Window (K : ℕ → Curve) (L : ℕ → ℝ) (l h : ℝ) (k : ℕ) : Prop where
  le : l ≤ h
  count : ∀ᶠ n in atTop,
    (roots (K n) (l*L n) (h*L n)).Finite ∧
    (roots (K n) (l*L n) (h*L n)).ncard = k ∧
    roots (K n) (l*L n) (h*L n) ⊆ Ioo (l*L n) (h*L n)
  mass : ∀ b : Bool, Tendsto (fun n =>
    ∫ t in l*L n..h*L n, signal b (K n) t) atTop (𝓝 (k:ℝ))

def response (ha : 0 < α) (S : ℕ → ℕ → ℝ) (N : ℕ → Option ℕ) (n : ℕ) :=
  tail ha (S n) 0 (N n)

theorem first_covered (hN : Long N L v) : ∀ᶠ n in atTop, covers 1 (N n) := by
  filter_upwards [hN 0 le_rfl] with n hn
  intro m hm
  rw [hm] at hn
  exact Nat.succ_le_succ (Nat.zero_le _) |>.trans hn

theorem window_of_cells (ha : 0 < α) (ht : Tracks f S L v) (hN : Long N L v)
    (hl : l ≤ h) (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      Cell α (S n) (N n) (l*L n) (h*L n) k δ) :
    Window (response ha S N) L l h k := by
  have hw (δ : ℝ) (hd : 0 < δ) := ((hc δ hd).and (first_covered hN)).mono
    (fun n hn => hn.1.correct ha (ht.start n) hn.2 (mul_le_mul_of_nonneg_right hl (ht.scale n).le))
  refine ⟨hl,?_,?_⟩
  · filter_upwards [hw 1 one_pos] with n hn using ⟨hn.1,hn.2.1,hn.2.2.1⟩
  intro b
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hw (ε/2) (half_pos he)] with n hn
  rw [Real.dist_eq]
  exact (hn.2.2.2 b).trans_lt (half_lt_self he)

theorem Window.join (x : Window K L l z j) (y : Window K L z h k)
    (hp : ∀ n, 0 < L n) (hs : ∀ᶠ n in atTop, Admissible (K n)) :
    Window K L l h (j+k) := by
  refine ⟨x.le.trans y.le,?_,?_⟩
  · filter_upwards [x.count,y.count] with n hx hy
    have hl := mul_le_mul_of_nonneg_right x.le (hp n).le
    have hh := mul_le_mul_of_nonneg_right y.le (hp n).le
    have he : roots (K n) (l*L n) (h*L n) =
        roots (K n) (l*L n) (z*L n) ∪ roots (K n) (z*L n) (h*L n) := by
      ext a
      simp only [roots,mem_setOf_eq,mem_Icc,mem_union]
      grind
    have hd : Disjoint (roots (K n) (l*L n) (z*L n)) (roots (K n) (z*L n) (h*L n)) :=
      Set.disjoint_left.mpr fun _ ha hb => (not_lt.mpr ha.1.2) (hy.2.2 hb).1
    rw [he,ncard_union_eq hd hx.1 hy.1,hx.2.1,hy.2.1]
    exact ⟨hx.1.union hy.1,rfl,union_subset
      (hx.2.2.trans (Ioo_subset_Ioo le_rfl hh)) (hy.2.2.trans (Ioo_subset_Ioo hl le_rfl))⟩
  intro b
  rw [Nat.cast_add]
  refine ((x.mass b).add (y.mass b)).congr' ?_
  filter_upwards [hs] with n hn
  have hv := continuous_signal hn b
  exact intervalIntegral.integral_add_adjacent_intervals
    (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)

assert_kernel_only Window.join
assert_kernel_only window_of_cells

end TetraStereo.Engine.RingSaddle.Profile.Block

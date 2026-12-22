import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Graviterra — a metric obstruction to realizing the generic shear

A continuous additive bijection of a complete abelian metric group with
translation invariant distance, taking some vectors of size ≥ 1/2 arbitrarily
close to zero, forces every dense set to contain a copy of the Cantor set
as a set. No separability or uniformity of the inverse is assumed.
-/

noncomputable section

namespace Graviterra.ScalarDensity

open Filter Metric Function
open scoped Topology

variable {G : Type*} [AddCommGroup G] [MetricSpace G]
variable (F : G →+ G) (htr : ∀ x y : G, dist (x - y) 0 = dist x y)

def Collapse : Prop := ∀ δ : ℝ, 0 < δ → ∃ x : G, 1 / 2 ≤ dist x 0 ∧ dist (F x) 0 < δ

def Gap (ε : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ y : G, dist y 0 < δ ∧
    ∃ η : ℝ, 0 < η ∧ ∀ x : G, dist x 0 < ε → η ≤ dist (F x) y

include htr in
lemma translation (x y z : G) : dist (x + z) (y + z) = dist x y := by
  rw [← htr, add_sub_add_right_eq_sub, htr]

include htr in
theorem gap_of_collapse [CompleteSpace G] (hc : Continuous F) (hi : Injective F)
    (hbad : Collapse F) : ∃ ε, 0 < ε ∧ Gap F ε := by
  by_contra! hn
  have approx : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : G, dist y 0 < δ → ∀ η : ℝ, 0 < η →
        ∃ x : G, dist x 0 < ε ∧ dist (F x) y < η := by
    intro ε he
    have ng := hn ε he
    unfold Gap at ng
    push Not at ng
    exact ng
  let radii : ℕ → ℝ := fun n => (1 / 8) * (1 / 2) ^ n
  have hr (n : ℕ) : 0 < radii n := by unfold radii; positivity
  choose δ hd ha using fun n => approx (radii n) (hr n)
  obtain ⟨v, hv, hv'⟩ := hbad (δ 0) (hd 0)
  let X (n : ℕ) := {x : G // dist (F x) (F v) < δ n}
  have step (n : ℕ) (x : X n) : ∃ y : X (n+1),
      dist x.val y.val ≤ radii n ∧ dist (F y.val) (F v) < radii n := by
    have hs : dist (F v - F x.val) 0 < δ n := by
      rw [htr, dist_comm]
      exact x.property
    obtain ⟨z, hz, hF⟩ := ha n _ hs _ (lt_min (hd (n+1)) (hr n))
    have key : dist (F (z + x.val)) (F v) = dist (F z) (F v - F x.val) := by
      rw [map_add, ← translation htr (F z) _ (F x.val), sub_add_cancel]
    refine ⟨⟨z + x.val, key ▸ (lt_min_iff.mp hF).1⟩, ?_, ?_⟩
    · change dist x.val (z + x.val) ≤ radii n
      rw [dist_comm, ← htr, add_sub_cancel_right]
      exact hz.le
    · exact key.trans_lt (lt_min_iff.mp hF).2

  choose f hf using step
  have hz : dist (F 0) (F v) < δ 0 := by rw [map_zero, dist_comm]; exact hv'
  let u : (n : ℕ) → X n := Nat.rec (motive := X) ⟨0, hz⟩ f
  let a : ℕ → G := fun n => (u n).val
  have inc (n : ℕ) : dist (a n) (a (n+1)) ≤ (1 / 8) * (1 / 2) ^ n :=
    (hf n (u n)).1
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) (1 / 8) (by norm_num) inc)
  have bd := dist_le_of_le_geometric_of_tendsto₀ (1 / 2) (1 / 8) (by norm_num) inc hw
  change dist 0 w ≤ _ at bd
  have hr0 : Tendsto radii atTop (𝓝 0) := by
    simpa [radii] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (1 / 8 : ℝ)
  have hw' : Tendsto (fun n => F (a (n+1))) atTop (𝓝 (F v)) := by
    rw [Metric.tendsto_atTop]
    intro ε he
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hr0.eventually (gt_mem_nhds he))
    exact ⟨N, fun n hn' => lt_trans (hf n (u n)).2 (hN n hn')⟩
  have eq := hi (tendsto_nhds_unique
    (((hc.tendsto _).comp hw).comp (tendsto_add_atTop_nat 1)) hw')
  rw [eq, dist_comm] at bd
  linarith

structure Node (G : Type*) where
  center : G
  radius : ℝ
  pos : 0 < radius

variable {F} {ε : ℝ}

def refines (p q : Node G) : Prop :=
  dist p.center q.center + q.radius ≤ p.radius ∧ q.radius ≤ p.radius / 2

def separate (F : G →+ G) (ε : ℝ) (p q : Node G) : Prop :=
  ∀ x y : G, dist (F x) p.center ≤ p.radius → dist (F y) q.center ≤ q.radius →
      ε ≤ dist x y

include htr in
theorem split (hg : Gap F ε) (p : Node G) :
    ∃ a b : Node G, refines p a ∧ refines p b ∧ separate F ε a b := by
  obtain ⟨v, hv, η, hη, ha⟩ := hg (p.radius / 2) (half_pos p.pos)
  let r := min (p.radius / 2) (η / 3)
  have hr : 0 < r := lt_min (half_pos p.pos) (by linarith)
  have hrp : r ≤ p.radius / 2 := min_le_left _ _
  have hrη : r ≤ η / 3 := min_le_right _ _
  have hs : dist (v + p.center) p.center = dist v 0 := by
    rw [← htr, add_sub_cancel_right]
  refine ⟨⟨p.center, r, hr⟩, ⟨v + p.center, r, hr⟩, ?_, ?_, ?_⟩
  · change dist p.center p.center + r ≤ p.radius ∧ r ≤ p.radius / 2
    rw [dist_self]
    exact ⟨by linarith, hrp⟩
  · change dist p.center (v + p.center) + r ≤ p.radius ∧ r ≤ p.radius / 2
    rw [dist_comm, hs]
    exact ⟨by linarith, hrp⟩
  intro x y hx hy
  change dist (F x) p.center ≤ r at hx
  change dist (F y) (v + p.center) ≤ r at hy
  by_contra! h
  have hu := ha (y - x) (by rw [htr, dist_comm]; exact h)
  rw [map_sub, ← translation htr _ _ (F x), sub_add_cancel] at hu
  have ht := dist_triangle (F y) (v + p.center) (v + F x)
  rw [add_comm v p.center, add_comm v (F x), translation htr, dist_comm p.center] at ht
  rw [add_comm v (F x)] at hu
  rw [add_comm v p.center] at hy
  linarith

variable [CompleteSpace G]

omit [AddCommGroup G] in
theorem branch (u : ℕ → Node G) (hr : ∀ n, refines (u n) (u (n+1))) :
    ∃ x : G, ∀ n, dist x (u n).center ≤ (u n).radius := by
  let f := fun n => (u n).center
  have rad (n : ℕ) : (u n).radius ≤ (u 0).radius * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      linarith only [ih, (hr n).2]
  have inc (n : ℕ) : dist (f n) (f (n+1)) ≤ (u 0).radius * (1 / 2 : ℝ) ^ n := by
    dsimp [f]
    linarith only [(hr n).1, (u (n+1)).pos, rad n]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) _ (by norm_num) inc)
  refine ⟨x, fun n => ?_⟩
  have hnest (m : ℕ) (hm : n ≤ m) :
      dist (f m) (f n) + (u m).radius ≤ (u n).radius := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have hstep : dist (f (m+1)) (f m) + (u (m+1)).radius ≤ (u m).radius := by
        rw [dist_comm]
        exact (hr m).1
      linarith only [hstep, ih, dist_triangle (f (m+1)) (f m) (f n)]
  apply le_of_tendsto (hx.dist (tendsto_const_nhds (x := (u n).center)))
  exact eventually_atTop.2 ⟨n, fun m hm =>
    le_trans (le_add_of_nonneg_right (u m).pos.le) (hnest m hm)⟩

include htr in
theorem separated_set (hg : Gap F ε) (hs : Surjective F) :
    ∃ f : (ℕ → Bool) → G, ∀ u v, dist (f u) (f v) < ε → u = v := by
  choose a b h1 h2 h3 using split htr hg
  let u (s : ℕ → Bool) : ℕ → Node G :=
    Nat.rec ⟨0, 1, zero_lt_one⟩ (fun n p => if s n then b p else a p)
  have step (s : ℕ → Bool) (n : ℕ) :
      u s (n+1) = if s n then b (u s n) else a (u s n) := rfl
  have next (s : ℕ → Bool) (n : ℕ) : refines (u s n) (u s (n+1)) := by
    rw [step]
    split_ifs
    · exact h2 _
    · exact h1 _
  choose point hp using fun s => branch (u s) (next s)
  choose f hf using fun s => hs (point s)
  have close (s : ℕ → Bool) (n : ℕ) :
      dist (F (f s)) (u s n).center ≤ (u s n).radius := by
    rw [hf]
    exact hp s n
  refine ⟨f, fun s t h => ?_⟩
  have equiv : ∀ n, u s n = u t n ∧ s n = t n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have eq : u s n = u t n := by
        cases n with
        | zero => rfl
        | succ k =>
          obtain ⟨h₁, h₂⟩ := ih k (Nat.lt_succ_self k)
          rw [step, step, h₂, h₁]
      refine ⟨eq, ?_⟩
      have cs := close s (n+1)
      have ct := close t (n+1)
      rw [step, eq] at cs
      rw [step] at ct
      cases hsn : s n <;> cases htn : t n <;> try rfl
      · simp only [hsn, Bool.false_eq_true, ↓reduceIte] at cs
        simp only [htn, ↓reduceIte] at ct
        exact False.elim (not_lt_of_ge (h3 _ _ _ cs ct) h)
      · simp only [hsn, ↓reduceIte] at cs
        simp only [htn, Bool.false_eq_true, ↓reduceIte] at ct
        exact False.elim (not_lt_of_ge (h3 _ _ _ ct cs) ((dist_comm (f t) (f s)).trans_lt h))
  exact funext fun n => (equiv n).2

include htr in
/-- The Cantor set injects into any dense set in the original metric. -/
theorem density (hc : Continuous F) (hb : Bijective F) (hbad : Collapse F)
    {D : Set G} (hD : Dense D) : ∃ i : (ℕ → Bool) → D, Injective i := by
  obtain ⟨ε, hε, hg⟩ := gap_of_collapse F htr hc hb.1 hbad
  obtain ⟨f, hf⟩ := separated_set htr hg hb.2
  choose g hmem hdist using fun s => hD.exists_dist_lt (f s)
    (show 0 < ε / 3 from by linarith)
  refine ⟨fun s => ⟨g s, hmem s⟩, ?_⟩
  intro s t heq
  have eq : g s = g t := congrArg Subtype.val heq
  apply hf
  have hst := dist_triangle (f s) (g s) (f t)
  rw [eq, dist_comm (g t)] at hst
  have h₁ := hdist s
  rw [eq] at h₁
  linarith only [h₁, hdist t, hst, hε]

#print axioms gap_of_collapse
#print axioms split
#print axioms branch
#print axioms separated_set
#print axioms density
end Graviterra.ScalarDensity

import TetraStereo.Combinatorics.UniversalIndexSide
import TetraStereo.Combinatorics.UniversalInfinity
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Telescoping all the jumps on the real line

Subtract from the right-hand sign the sum of jumps up through the current
point. The result is locally constant, including at each root. Connectedness
makes it constant everywhere, so its two values at infinity agree. The sum
may include extra cuts. We need no choice of a sorted list of real roots.
-/

namespace TetraStereo.Combinatorics.UniversalIndex

open Polynomial Filter Universal
open scoped Topology

noncomputable section

private def through (p : ℝ[X]) (s : Finset ℝ) (x : ℝ) : ℤ :=
  ∑ z ∈ s, if z ≤ x then jump p z else 0

private theorem stable (s : Finset ℝ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ s, z ≠ x → z ≠ y ∧ (z ≤ y ↔ z ≤ x) := by
  rw [eventually_all_finset]
  intro z _
  rcases lt_trichotomy z x with h|h|h
  · filter_upwards [eventually_gt_nhds h] with y hy
    exact fun _ => ⟨hy.ne,iff_of_true hy.le h.le⟩
  · exact Eventually.of_forall fun _ e => (e h).elim
  filter_upwards [eventually_lt_nhds h] with y hy
  exact fun _ => ⟨hy.ne',iff_of_false (not_le.mpr hy) (not_le.mpr h)⟩

private theorem compensated (p : ℝ[X]) (s : Finset ℝ) (hs : ∀ x, p.eval x = 0 → x ∈ s) :
    IsLocallyConstant (fun x => plus p x - through p s x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
  intro x
  filter_upwards [stable s x,eventually_nhdsWithin_iff.mp (near_minus p x),
    eventually_nhdsWithin_iff.mp (near_plus p x)] with y hy hl hr
  by_cases he : y = x
  · rw [he]
  have hn : p.eval y ≠ 0 := fun e => (hy y (hs y e) he).1 rfl
  rw [(signs_regular p y hn).1]
  rcases lt_or_gt_of_ne he with hyx|hxy
  · have single : (∑ z ∈ s, if z = x then jump p x else 0) = jump p x := by
      by_cases hx : x ∈ s
      · simp [hx]
      have hz := jump_regular p x (mt (hs x) hx)
      simp [hz]
    have step : through p s x - through p s y = jump p x := by
      unfold through
      rw [← Finset.sum_sub_distrib]
      refine Eq.trans (Finset.sum_congr rfl ?_) single
      intro z hz
      by_cases e : z = x
      · simp [e,not_le.mpr hyx]
      simp [e,(hy z hz e).2]
    rw [hl hyx]
    unfold jump at step
    omega
  have step : through p s x = through p s y := by
    unfold through
    refine Finset.sum_congr rfl ?_
    intro z hz
    by_cases e : z = x
    · simp [e,hxy.le]
    simp only [(hy z hz e).2]
  rw [hr hxy,step]

theorem jump_sum (p : ℝ[X]) (s : Finset ℝ) (hs : ∀ x, p.eval x = 0 → x ∈ s) :
    ∑ x ∈ s, jump p x = infinitySign p true - infinitySign p false := by
  have htop : ∀ᶠ x in atTop, ∀ z ∈ s, z < x :=
    (eventually_all_finset s).mpr fun z _ => eventually_gt_atTop z
  have hbot : ∀ᶠ x in atBot, ∀ z ∈ s, x < z :=
    (eventually_all_finset s).mpr fun z _ => eventually_lt_atBot z
  obtain ⟨x,hx,rx⟩ := (htop.and (eventually_right p)).exists
  obtain ⟨y,hy,ly⟩ := (hbot.and (eventually_left p)).exists
  have xne : p.eval x ≠ 0 := fun e => (hx x (hs x e)).false
  have yne : p.eval y ≠ 0 := fun e => (hy y (hs y e)).false
  have sx : through p s x = ∑ z ∈ s, jump p z :=
    Finset.sum_congr rfl (fun z hz => if_pos (hx z hz).le)
  have sy : through p s y = 0 :=
    Finset.sum_eq_zero (fun z hz => if_neg (not_le.mpr (hy z hz)))
  have h := (compensated p s hs).apply_eq_of_preconnectedSpace x y
  rw [(signs_regular p x xne).1,(signs_regular p y yne).1,rx,ly,sx,sy] at h
  omega

assert_kernel_only jump_sum

end

end TetraStereo.Combinatorics.UniversalIndex

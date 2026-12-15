import TetraStereo.Combinatorics.UniversalSign
import Mathlib.Analysis.Polynomial.Basic

/-! # Reading both unbounded intervals from the leading term -/

namespace TetraStereo.Combinatorics.Universal

open Polynomial Filter Asymptotics
open scoped Topology

theorem equivalent_sign {l : Filter ℝ} {f g : ℝ → ℝ} (h : f ~[l] g) :
    ∀ᶠ x in l, sign (f x) = sign (g x) := by
  obtain ⟨a,ha,he⟩ := h.exists_eq_mul
  filter_upwards [he,ha.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx hp
  rw [hx,Pi.mul_apply,sign_mul,sign_pos hp,one_mul]

theorem eventually_right (p : ℝ[X]) : ∀ᶠ x in atTop, sign (p.eval x) = infinitySign p true := by
  filter_upwards [equivalent_sign p.isEquivalent_atTop_lead, eventually_gt_atTop (0:ℝ)]
    with x hx hp
  rw [hx,sign_mul,sign_pow,sign_pos hp,one_pow]
  rfl

theorem eventually_left (p : ℝ[X]) : ∀ᶠ x in atBot, sign (p.eval x) = infinitySign p false := by
  filter_upwards [equivalent_sign p.isEquivalent_atBot_lead, eventually_lt_atBot (0:ℝ)]
    with x hx hp
  rw [hx,sign_mul,sign_pow,sign_neg hp]
  rfl

theorem infinity_mul (p q : ℝ[X]) (b : Bool) :
    infinitySign (p*q) b = infinitySign p b * infinitySign q b := by
  cases b
  · obtain ⟨x,hx,hp,hq⟩ := ((eventually_left (p*q)).and
      ((eventually_left p).and (eventually_left q))).exists
    rw [←hx,eval_mul,sign_mul,hp,hq]
  obtain ⟨x,hx,hp,hq⟩ := ((eventually_right (p*q)).and
    ((eventually_right p).and (eventually_right q))).exists
  rw [←hx,eval_mul,sign_mul,hp,hq]

assert_kernel_only eventually_right
assert_kernel_only eventually_left
assert_kernel_only infinity_mul
end TetraStereo.Combinatorics.Universal

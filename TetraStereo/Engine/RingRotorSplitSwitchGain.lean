import TetraStereo.Engine.RingRotorSplitSwitchPrefix

/-!
# From separated prefix sums to the two precision gains

A positive multiplier t scales inverse displacement variance. The
same prefixes must work for all fixed gains compared on a given schedule.
No upper bound on the length or information of the continuation is needed.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace TetraStereo.Engine.RingSaddle.Response
open Bridge

def scale (t : ℝ) (u : Word) := u.map fun p => (p.1,p.2/t)
def reading (a : ℝ) (u : Word) (t : ℝ) := precision a (scale t u)

variable {a t : ℝ} {u v : Word}

theorem Good.scale_good (h : Good u) (ht : 0 < t) : Good (scale t u) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact ⟨(h _ hq).1,div_nonneg (h _ hq).2 ht.le⟩

theorem scale_sums (a t : ℝ) (u : Word) :
    W a (scale t u) = W a u ∧ Q (scale t u) = Q u / t := by
  induction u with
  | nil => simp [scale,Q,W]
  | cons p u ih =>
    obtain ⟨r,e⟩ := p
    have he : scale t ((r,e)::u) = (r,e/t)::scale t u := rfl
    rw [he,W,Q,W,Q,ih.1,ih.2,← add_div,div_right_comm]
    exact ⟨rfl,rfl⟩

theorem bounds (ha : 0 ≤ a) (ht : 0 < t) (hu : Good u) (hv : Good v) :
    W a u / (1 + Q u * W a u / t) ≤ reading a (u++v) t ∧
    (0 < Q u → reading a (u++v) t ≤ W a u + t / Q u) := by
  obtain ⟨hl,hh⟩ := envelope ha (hu.scale_good ht) (hv.scale_good ht).valid
  have he : scale t (u++v) = scale t u ++ scale t v := List.map_append
  rw [reading,he]
  have hw := W_nonneg a (scale t u)
  have hz := mul_nonneg (P_nonneg (scale t u)) (precision_nonneg (a := a)
    (hv.scale_good ht).valid)
  constructor
  · refine le_trans ?_ ((mono (hu.scale_good ht).q hw (le_add_of_nonneg_right hz)).trans hl)
    rw [shunt,(scale_sums a t u).1,(scale_sums a t u).2,div_mul_eq_mul_div]
  · intro hq
    refine hh.trans ?_
    rw [(scale_sums a t u).1,(scale_sums a t u).2]
    apply add_le_add le_rfl
    rw [shunt,div_le_div_iff₀ (by positivity) hq]
    rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ ht.ne',mul_comm]
    linarith

theorem at_prefix (ha : 0 ≤ a) (ht : 0 < t) (hv : Good v) (h : u <+: v) :
    W a u / (1 + Q u * W a u / t) ≤ reading a v t ∧
    (0 < Q u → reading a v t ≤ W a u + t / Q u) := by
  obtain ⟨w,rfl⟩ := h
  exact bounds ha ht (fun _ hx => hv _ (List.mem_append_left _ hx))
    (fun _ hx => hv _ (List.mem_append_right _ hx))

assert_kernel_only at_prefix
end TetraStereo.Engine.RingSaddle.Response

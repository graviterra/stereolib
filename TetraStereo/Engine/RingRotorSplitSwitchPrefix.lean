import TetraStereo.Engine.RingRotorSplitSwitchBounds

/-! # Prefix envelopes uniform over all future observations -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Response
open Bridge
abbrev Word := List (ℝ × ℝ)

def Good (u : Word) := ∀ p ∈ u, 0 < p.1 ∧ 0 ≤ p.2

def W (a : ℝ) : Word → ℝ
  | [] => 0
  | (r,_) :: u => (r+a)^2 + r^2 * W a u

def Q : Word → ℝ
  | [] => 0
  | (r,e) :: u => (e + Q u)/r^2

def P (u : Word) := (u.map Prod.fst).prod ^ 2

variable {u v : Word} {a t : ℝ}

theorem W_nonneg (a : ℝ) (u : Word) : 0 ≤ W a u := by
  induction u with
  | nil => exact le_rfl
  | cons p u ih => cases p; rw [W]; positivity

theorem P_nonneg (u : Word) : 0 ≤ P u := sq_nonneg _

theorem Good.q (h : Good u) : 0 ≤ Q u := by
  induction u with
  | nil => exact le_rfl
  | cons p u ih =>
    obtain ⟨r,e⟩ := p
    have he : 0 ≤ e := (h _ (List.mem_cons_self ..)).2
    have hx := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    rw [Q]
    positivity

theorem Good.valid (h : Good u) : ∀ p ∈ u, 0 ≤ p.2 := fun _ hm => (h _ hm).2

theorem envelope (ha : 0 ≤ a) (hu : Good u) (hv : ∀ p ∈ v, 0 ≤ p.2) :
    shunt (Q u) (W a u + P u * precision a v) ≤ precision a (u ++ v) ∧
    precision a (u ++ v) ≤ W a u + shunt (Q u) (P u * precision a v) := by
  induction u with
  | nil => simp [P,W,Q,shunt]
  | cons p u ih =>
    obtain ⟨r,e⟩ := p
    obtain ⟨hr,he⟩ : 0 < r ∧ 0 ≤ e := hu _ (List.mem_cons_self ..)
    have h : Good u := fun _ hm => hu _ (List.mem_cons_of_mem _ hm)
    have hx := precision_nonneg (a := a) hv
    have hp : 0 ≤ P u * precision a v := mul_nonneg (P_nonneg _) hx
    have hw := W_nonneg a u
    have hq := h.q
    have hi : 0 ≤ precision a (u ++ v) :=
      precision_nonneg (fun _ hm => (List.mem_append.mp hm).elim (h.valid _) (hv _))
    have hn := local_bounds ha he hr hi
    have he' : 0 ≤ e/r^2 := by positivity
    have hq' : 0 ≤ Q u/r^2 := by positivity
    have hh : P ((r,e)::u) = r^2 * P u := by simp [P,mul_pow]
    rw [List.cons_append,precision,hh,Q,W,add_div]
    constructor
    · refine le_trans ?_ hn.1
      rw [add_assoc,mul_assoc,← mul_add,← join he' hq' (by positivity)]
      apply mono he' (by unfold shunt; positivity)
      refine (add_le hq' (sq_nonneg _) (by positivity)).trans ?_
      rw [← rescale (q := Q u) hr]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih h).1 (sq_nonneg _))
    · refine hn.2.trans ?_
      rw [mul_assoc,← join he' hq' (by positivity),add_assoc,← rescale (q := Q u) hr,
        ← rescale (q := e) hr,← mul_add]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (mono he hi (ih h).2).trans (add_le he hw (nonneg hq hp))

assert_kernel_only envelope
end TetraStereo.Engine.RingSaddle.Response

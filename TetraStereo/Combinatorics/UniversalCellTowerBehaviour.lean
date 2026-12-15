import TetraStereo.Combinatorics.UniversalCellTower
import TetraStereo.Combinatorics.UniversalCellTopology
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform monotonicity on each prefix sign region

The vertical mean value theorem identifies the sign of every positive
step with the derivative sign at an intermediate point. A fixed prefix
makes that sign independent of both the point and the fibre. Zero is
allowed on the whole region, including when all fibres are singletons.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Set

variable {α : Type}

theorem sign_step (e : Expr (Option α)) (x : α → ℝ) {t u : ℝ} (lt : t < u) :
    ∃ v ∈ Ioo t u, sign (e.eval (above x u) - e.eval (above x t)) =
      sign ((diff e).eval (above x v)) := by
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (fun z => e.eval (above x z))
    (fun z => (diff e).eval (above x z)) lt
    (fun z _ => (hasDerivAt e x z).continuousAt.continuousWithinAt)
    (fun z _ => hasDerivAt e x z)
  refine ⟨v,hv,?_⟩
  have pos := sub_pos.mpr lt
  rw [← (eq_div_iff pos.ne').mp he,sign_mul,sign_pos pos,mul_one]

theorem tower_behaviour (f : Formula (Option α)) {l r : List (Expr (Option α))} {e}
    (h : tower f = l ++ e :: r) {B : Set (α → ℝ)} {J : (α → ℝ) → Set ℝ}
    (hJ : Fibres B J)
    (hs : ∀ x ∈ B, ∀ t ∈ J x, ∀ y ∈ B, ∀ u ∈ J y,
      signs l (above x t) = signs l (above y u)) :
    Behaviour B J (fun x t => e.eval (above x t)) := by
  have step (x) (hx : x ∈ B) (t) (ht : t ∈ J x) (u) (hu : u ∈ J x) (lt : t < u)
      (y) (hy : y ∈ B) (w) (hw : w ∈ J y) :
      sign (e.eval (above x u) - e.eval (above x t)) = sign ((diff e).eval (above y w)) := by
    obtain ⟨v,hv,ev⟩ := sign_step e x lt
    have hj := (hJ.interval x hx).out ht hu (Ioo_subset_Icc_self hv)
    exact ev.trans (tower_diff f h (hs x hx v hj y hy w hw))
  by_cases zero : ∀ x ∈ B, ∀ t ∈ J x, (diff e).eval (above x t) = 0
  · left
    intro x hx t ht u hu
    have eq (a) (ha : a ∈ J x) (b) (hb : b ∈ J x) (lt : a < b) :
        e.eval (above x b) = e.eval (above x a) :=
      sub_eq_zero.mp ((sign_agree (step x hx a ha b hb lt x hx a ha)).2.2.mpr (zero x hx a ha))
    rcases lt_trichotomy t u with lt|rfl|gt
    · exact (eq t ht u hu lt).symm
    · rfl
    exact eq u hu t ht gt
  push Not at zero
  obtain ⟨y,hy,w,hw,ne⟩ := zero
  right
  intro x hx
  rcases lt_or_gt_of_ne ne with neg|pos
  · right
    intro t ht u hu lt
    exact sub_neg.mp ((sign_agree (step x hx t ht u hu lt y hy w hw)).1.mpr neg)
  left
  intro t ht u hu lt
  exact sub_pos.mp (lt_of_not_ge fun le =>
    pos.not_ge ((sign_agree (step x hx t ht u hu lt y hy w hw)).2.1.mp le))

assert_kernel_only sign_step
assert_kernel_only tower_behaviour

end TetraStereo.Combinatorics.Universal.Cell

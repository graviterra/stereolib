import TetraStereo.Engine.RingStrychnine
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Eliminating three responses with an independent gain

Rational row reduction applied to real differences of scaled populations.
After reduction only positions zero and i remain. Sign checks are affine
in the first ratio and suffice at the endpoints.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactPivot
abbrev I := Fin 5
abbrev Row := I → ℚ
abbrev Vec := I → ℝ

structure Panel where
  x : Row
  y : Row
  z : Row

def minor (a b c : Row) (j k l : I) : ℚ :=
  a j * (b k * c l - b l * c k) -
  b j * (a k * c l - a l * c k) +
  c j * (a k * b l - a l * b k)

def det (i : I) (a b c : Row) : ℚ :=
  if i = 1 then minor a b c 2 3 4 else
  if i = 2 then minor a b c 1 3 4 else
  if i = 3 then minor a b c 1 2 4 else minor a b c 1 2 3

def reduce (P : Panel) (i : I) (f : Row) : Row := fun j =>
  det i P.x P.y P.z * f j - det i f P.y P.z * P.x j -
  det i P.x f P.z * P.y j - det i P.x P.y f * P.z j

noncomputable section
def read (v : Vec) (f : Row) : ℝ := ∑ j, (f j : ℝ) * v j

def Invisible (P : Panel) (v : Vec) : Prop :=
  read v P.x = 0 ∧ read v P.y = 0 ∧ read v P.z = 0

theorem reduction {P : Panel} {v : Vec} (hv : Invisible P v) (i : I) (f : Row) :
    read v (reduce P i f) = (det i P.x P.y P.z : ℝ) * read v f := by
  have t : read v (reduce P i f) =
      (det i P.x P.y P.z : ℝ) * read v f - (det i f P.y P.z : ℝ) * read v P.x -
      (det i P.x f P.z : ℝ) * read v P.y - (det i P.x P.y f : ℝ) * read v P.z := by
    simp only [read, reduce, Rat.cast_sub, Rat.cast_mul, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, Finset.mul_sum]
  rw [t, hv.1, hv.2.1, hv.2.2]
  ring

def residual (a b : Row) (q : ℝ) (j : I) : ℝ := (a j : ℝ) - q * (b j : ℝ)

def HasSign (a b : Row) (lo hi : ℚ) (j : I) (s : ℚ) : Prop :=
  0 < s * (a j - lo * b j) ∧ 0 < s * (a j - hi * b j)

instance (a b : Row) (lo hi : ℚ) (j : I) (s : ℚ) :
    Decidable (HasSign a b lo hi j s) := by unfold HasSign; infer_instance

theorem signed {a b : Row} {lo hi : ℚ} {j : I} {s : ℚ} {q : ℝ}
    (h : HasSign a b lo hi j s) (hl : (lo : ℝ) ≤ q) (hu : q ≤ (hi : ℝ)) :
    0 < (s : ℝ) * residual a b q j := by
  have l : 0 < (s : ℝ) * residual a b lo j := by unfold residual; exact_mod_cast h.1
  have u : 0 < (s : ℝ) * residual a b hi j := by unfold residual; exact_mod_cast h.2
  unfold residual at *
  rcases le_total 0 ((s : ℝ) * b j) with hs|hs
  · linarith only [u,mul_nonneg (sub_nonneg.mpr hu) hs]
  · linarith only [l,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hs]

def Check (P : Panel) (f g : Row) (lo hi : ℚ) (i : I) (s : ℚ) : Prop :=
  let a := reduce P i f
  let b := reduce P i g
  (∀ j, j ≠ 0 → j ≠ i → a j = 0 ∧ b j = 0) ∧
   ((HasSign a b lo hi i 1 ∧ HasSign a b lo hi 0 (-s)) ∨
    (HasSign a b lo hi i (-1) ∧ HasSign a b lo hi 0 s))

instance (P : Panel) (f g : Row) (lo hi : ℚ) (i : I) (s : ℚ) :
    Decidable (Check P f g lo hi i s) := by unfold Check; dsimp only; infer_instance

/-- s gives the relative sign of entries i and 0. They vanish together. -/
theorem sign_rule {P : Panel} {f g : Row} {lo hi : ℚ} {i : I} {s : ℚ}
    {q : ℝ} {v : Vec} (hv : Invisible P v) (he : read v f = q * read v g)
    (hl : (lo : ℝ) ≤ q) (hu : q ≤ (hi : ℝ)) (hi0 : i ≠ 0)
    (h : Check P f g lo hi i s) :
    ∃ k : ℝ, 0 < k ∧ (s : ℝ) * v i = k * v 0 := by
  let a := reduce P i f
  let b := reduce P i g
  let r := residual a b q
  have eqn : r 0 * v 0 + r i * v i = 0 := by
    calc
      _ = ∑ j ∈ ({0,i} : Finset I), r j * v j := by simp [Ne.symm hi0]
      _ = ∑ j, r j * v j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        obtain ⟨ha,hb⟩ := h.1 j hj.1 hj.2
        change ((reduce P i f j : ℝ) - q * (reduce P i g j : ℝ)) * v j = 0
        rw [ha,hb]
        simp
      _ = read v a - q * read v b := by
        simp only [r,residual,read,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
      _ = 0 := by
        unfold a b
        rw [reduction hv, reduction hv, he]
        ring
  have p : 0 < -((s : ℝ) * r 0) / r i := by
    rcases h.2 with ⟨a₁,b₁⟩|⟨a₁,b₁⟩
    · apply div_pos
      · simpa [r, a, b] using signed b₁ hl hu
      · simpa [r, a, b] using signed a₁ hl hu
    · apply div_pos_of_neg_of_neg
      · exact neg_neg_of_pos (signed b₁ hl hu)
      · simpa [r, a, b] using signed a₁ hl hu
  refine ⟨_, p, ?_⟩
  have ne : r i ≠ 0 := fun e => by rw [e, div_zero] at p; exact lt_irrefl _ p
  rw [div_mul_eq_mul_div, eq_div_iff ne]
  linear_combination (s : ℝ) * eqn

assert_kernel_only reduction
assert_kernel_only signed
assert_kernel_only sign_rule
end
end TetraStereo.Engine.RingContactPivot

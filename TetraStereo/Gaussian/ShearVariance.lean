import TetraStereo.Gaussian.ShearWeights
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Graviterra — exact second moment for perturbing a weighted observation

Use scores before division by √m. At m=2N⁴ a threshold tN² amounts to
threshold t/√2 in standard units. Arbitrary real thresholds are retained,
and this parametrization gives a particularly simple variance identity.
-/

noncomputable section
namespace Graviterra.Shear
open Finset

abbrev Params (K : Type) := K × K × K × K
abbrev Test := Params ℝ

def rational (x : Params ℚ) : Test :=
  ((x.1 : ℝ), (x.2.1 : ℝ), (x.2.2.1 : ℝ), (x.2.2.2 : ℝ))

namespace Test
variable {m : ℕ}

def score (p : Test) := weighted p.1 p.2.1 p.2.2.1

def threshold (p : Test) (N : ℕ) : ℝ := (N:ℝ)^2 * p.2.2.2

def margin (p : Test) (N : ℕ) (w : Word m) : ℝ :=
  p.score.value w - p.threshold N

def variance (p : Test) : ℝ := p.1^2 + p.2.1^2 + p.2.2.1^2

def error (p : Test) : ℝ := 2 * p.variance + p.2.2.2^2

lemma signed_sub (a b : ℝ) (x : Bool) :
    signed (a-b) x = signed a x - signed b x := by
  cases x <;> simp [signed]
  all_goals ring

lemma triple_sub (a b c d e f : ℝ) (x : Site) :
    triple (a-b) (c-d) (e-f) x = triple a c e x - triple b d f x := by
  simp only [triple, signed_sub]
  ring

lemma margin_sub (p q : Test) (N : ℕ) (w : Word m) :
    (p - q).margin N w = p.margin N w - q.margin N w := by
  simp only [margin, threshold, score, weighted_sum, Prod.fst_sub, Prod.snd_sub,
    triple_sub, Finset.sum_sub_distrib]
  ring

lemma site_energy (C Y t a b c : ℝ) :
    (∑ i : Site, C * (Y + (t - triple a b c i)^2)) =
      8 * C * (Y + (a^2 + b^2 + c^2) + t^2) := by
  simp only [Site, Fintype.sum_prod_type, Fintype.sum_bool, triple, signed,
    Bool.false_eq_true, ite_false, ite_true]
  ring

theorem energy (p : Test) (m : ℕ) (t : ℝ) :
    (∑ w : Word m, (p.score.value w - t)^2) =
      (8:ℝ)^m * (m * p.variance + t^2) := by
  induction m generalizing t with
  | zero =>
    simp [Word, Score.value]
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Site)), Fintype.sum_prod_type]
    have h (i : Site) (w : Word m) :
        p.score.value (Fin.cons i w : Word (m+1)) - t =
          p.score.value w - (t - triple p.1 p.2.1 p.2.2.1 i) := by
      simp [score, weighted_sum, Fin.sum_univ_succ]
      ring
    change (∑ i : Site, ∑ w : Word m, (p.score.value (Fin.cons i w : Word (m+1)) - t)^2) = _
    simp only [h, ih]
    rw [site_energy]
    unfold variance
    push_cast
    ring

/-- Exact sum of squared perturbations, including a varying threshold. -/
theorem difference_energy (p q : Test) (N : ℕ) :
    (∑ w : Word (2*N^4), (p.margin N w - q.margin N w)^2) =
      (8:ℝ)^(2*N^4) * (N:ℝ)^4 * (p-q).error := by
  simp only [← margin_sub]
  unfold margin
  rw [energy]
  unfold threshold error
  push_cast
  ring

end Test

#print axioms Test.margin_sub
#print axioms Test.energy
#print axioms Test.difference_energy

end Graviterra.Shear
end

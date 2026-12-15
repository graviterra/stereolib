import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Dense progressions in binary cubes

A reflected square at an even score sum must return to the progression.
If the reflection leaves the binary span, the two parallel pairs must
have opposite parities. Four translates give the density threshold.
-/

namespace TetraStereo.Combinatorics.ContactDenseProgression

open Finset
open scoped Classical
noncomputable section

/-- Reflecting the second ordered score keeps an integer in the interval
when the score sum is even. The argument permits tied boundary values. -/
theorem square_reflection (a b c d n : ℤ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d < n)
    (parity : (a + b + c + d) % 2 = 0) :
    ∃ z : ℤ, 0 ≤ z ∧ z < n ∧ 2*z = a - b + c + d := by
  exact ⟨(a+b+c+d)/2-b, by omega, by omega, by omega⟩

/-- The four original points use the even settings of three disjoint
blocks. The complementary setting realizes the reflected score. -/
theorem odd_setting {R : Type*} [CommRing R] (base u v w : R) :
    2 * (base + w) = base - (base + u + v) + (base + u + w) +
      (base + v + w) := by
  ring

variable {G : Type*} [AddCommGroup G] [Fintype G]

def hit (P : G → Prop) (x : G) : ℕ := if P x then 1 else 0

private theorem shift (P : G → Prop) (a : G) :
    (∑ x, hit P (x + a)) = ∑ x, hit P x :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

/-- A set of density greater than three quarters provides complete
pairs on more than half the group for every prescribed direction. -/
theorem pair_density (P : G → Prop) (a : G)
    (many : 3 * Fintype.card G < 4 * ∑ x, hit P x) :
    Fintype.card G < 2 * ∑ x, hit (fun y => P y ∧ P (y+a)) x := by
  have point (x : G) : hit P x + hit P (x+a) ≤
      1 + hit (fun y => P y ∧ P (y+a)) x := by
    by_cases h : P x <;> by_cases k : P (x+a) <;> simp [hit, h, k]
  have h := sum_le_sum (s := univ) (fun x _ => point x)
  simp only [sum_add_distrib, shift, sum_const, card_univ, smul_eq_mul, mul_one] at h
  omega

/-- Each forbidden difference changes the Boolean color on the pair
domain. Three nonzero differences in a binary plane cannot all be
forbidden on a domain of density greater than one half. -/
theorem no_three_differences (Q : G → Prop) (color : G → Bool) (bad : G → Prop)
    (twice : ∀ x : G, x+x = 0)
    (many : Fintype.card G < 2 * ∑ x, hit Q x)
    (flip : ∀ x d, bad d → Q x → Q (x+d) → color x ≠ color (x+d))
    (b c : G) (hb : bad b) (hc : bad c) : ¬ bad (b+c) := by
  intro hbc
  have triangle (x s t : G) (hs : bad s) (ht : bad t) (hst : bad (s+t))
      (hx : Q x) (hu : Q (x+s)) (hv : Q (x+t)) : False := by
    have h1 := flip x s hs hx hu
    have h2 := flip x t ht hx hv
    have ha : (x+s)+(s+t) = x+t := by rw [← add_assoc, add_assoc x s, twice, add_zero]
    have h3 := flip (x+s) (s+t) hst hu
    rw [ha] at h3
    have same : color (x+s) = color (x+t) := by
      cases e : color x <;> cases f : color (x+s) <;> cases g : color (x+t) <;>
        simp_all
    exact h3 hv same
  have point (x : G) : hit Q x + hit Q (x+b) + hit Q (x+c) + hit Q (x+(b+c)) ≤ 2 := by
    have a1 := triangle x b c hb hc hbc
    have a2 := triangle x b (b+c) hb hbc (by simpa [← add_assoc, twice] using hc)
    have a3 := triangle x c (b+c) hc hbc (by
      rw [add_left_comm, twice, add_zero]; exact hb)
    have a4 := triangle (x+b) c (b+c) hc hbc (by
      rw [add_left_comm, twice, add_zero]; exact hb)
    rw [add_assoc x b c, ← add_assoc (x+b), add_assoc x b b, twice, add_zero] at a4
    unfold hit
    split_ifs <;> first | omega | contradiction | solve_by_elim
  have h := sum_le_sum (s := univ) (fun x _ => point x)
  simp only [sum_add_distrib, shift, sum_const, card_univ, smul_eq_mul] at h
  omega

/-- A dense set with the reflected-square parity rule forces the
obstruction form to have at most one nonzero value. No dimension of
the ambient binary spaces is specified. -/
theorem obstruction_unique {H : Type*} [AddCommGroup H] (P : G → Prop)
    (color : G → G → Bool) (B : G → G → H)
    (twice : ∀ x : G, x+x = 0) (twiceH : ∀ x : H, x+x = 0)
    (symm : ∀ x y, B x y = B y x)
    (add : ∀ x u v, B x (u+v) = B x u + B x v)
    (many : 3 * Fintype.card G < 4 * ∑ x, hit P x)
    (flip : ∀ a x d, B a d ≠ 0 → (P x ∧ P (x+a)) →
      (P (x+d) ∧ P (x+d+a)) → color a x ≠ color a (x+d))
    (a b c d : G) (hab : B a b ≠ 0) (hcd : B c d ≠ 0) :
    B a b = B c d := by
  have row (x y z : G) (h : B x y ≠ 0) (j : B x z ≠ 0) : B x y = B x z := by
    have h0 : B x (y+z) = 0 := by
      exact not_ne_iff.mp (no_three_differences _ (color x) (fun v => B x v ≠ 0)
        twice (pair_density P x many) (flip x) y z h j)
    rw [add] at h0
    exact add_right_cancel (h0.trans (twiceH (B x z)).symm)
  by_contra ne
  have hcb : B c b = 0 := by
    by_contra hn
    have hbc : B b c ≠ 0 := by rwa [symm]
    have hba : B b a ≠ 0 := by rwa [symm]
    exact ne ((symm a b).trans ((row b a c hba hbc).trans
      ((symm b c).trans (row c b d hn hcd))))
  have had : B a d = 0 := by
    by_contra hn
    have hda : B d a ≠ 0 := by rwa [symm]
    have hdc : B d c ≠ 0 := by rwa [symm]
    exact ne ((row a b d hab hn).trans ((symm a d).trans
      ((row d a c hda hdc).trans (symm d c))))
  have e : B (a+c) b = B a b := by
    rw [symm, add, symm b a, symm b c, hcb, add_zero]
  have f : B (a+c) d = B c d := by
    rw [symm, add, symm d a, symm d c, had, zero_add]
  exact ne (e.symm.trans ((row (a+c) b d (by rwa [e]) (by rwa [f])).trans f))

/-- Normalized third moment of zero and a shifted interval of M−1
values. The first three raw moments are supplied after clearing the
small denominators. -/
theorem skew_factor (M E s1 s2 s3 : ℤ)
    (first : 2*s1 = (M-1)*(M+2*E))
    (second : 6*s2 = (M-1)*(M*(2*M-1)+6*M*E+6*E^2))
    (third : 4*s3 = (M-1)*(M^2*(M-1)+2*M*(2*M-1)*E+6*M*E^2+4*E^3)) :
    4*(M^2*s3-3*M*s1*s2+2*s1^3) =
      -2*(M-1)*(M-2)*E*(E+M)*(2*E+M) := by
  linear_combination M^2*third - (2*M*s1)*second +
    (4*s1^2 + 2*s1*((M-1)*(M+2*E)) + ((M-1)*(M+2*E))^2 -
      M*(M-1)*(M*(2*M-1)+6*M*E+6*E^2))*first

/-- A set of bounded integer sums containing every residue must
contain the central interval. -/
theorem central_interval (A : Set ℤ) (M g z : ℤ) (hM : 0 < M)
    (cover : ∀ x : ℤ, ∃ y ∈ A, ∃ k : ℤ, y = x + k*M)
    (bounds : ∀ y ∈ A, 0 ≤ y ∧ y ≤ M-1+g)
    (lo : g ≤ z) (hi : z < M) : z ∈ A := by
  obtain ⟨y, hy, k, hk⟩ := cover z
  obtain ⟨l,h⟩ := bounds y hy
  rcases lt_trichotomy k 0 with neg | e | pos
  · have : k*M ≤ (-1)*M := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · subst k
    simpa [hk] using hy
  · have : 1*M ≤ k*M := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

/-- The three possible representatives in an odd period. -/
def three (n : ℤ → ℤ) (d j : ℤ) : ℤ := n (j-d) + n j + n (j+d)

/-- A finite version of the two-period obstruction. The odd layer n
uses original units. The even layer w uses doubled offsets. The
two local fold equations come from toggling a checked bit, given
support in the stated window. The last hypothesis counts the odd
layer by residue classes. -/
theorem two_period_obstruction (M k : ℤ) (l : ℕ) (n w : ℤ → ℤ)
    (four : M % 4 = 0) (odd : l % 2 = 1) (oddK : k % 2 = 1)
    (large : 99*M ≤ 100*k ∧ 100*k ≤ 101*M)
    (small : 49*M ≤ 100*(l : ℤ) ∧ 100*(l : ℤ) ≤ 51*M)
    (inside : ∀ t : ℤ, t % 2 = 1 → -95*M ≤ 100*t → 100*t ≤ 95*M → w t = 1)
    (outW : ∀ t : ℤ, 100*t ≤ -105*M ∨ 105*M ≤ 100*t → w t = 0)
    (outN : ∀ j : ℤ, 200*j ≤ -105*M ∨ 105*M ≤ 200*j → n j = 0)
    (foldK : ∀ j : ℤ, -62*M ≤ 200*j → 200*j ≤ 62*M →
      three n k j = w (2*j-k) + w (2*j+k))
    (foldL : ∀ j : ℤ, -40*M ≤ 200*j → 200*j ≤ 40*M →
      three n l j = w (2*j-l) + w (2*j+l))
    (total : (∑ i : Fin l, three n l ((i.val : ℤ) - (l : ℤ)/2)) = M) :
    False := by
  have quarter (j : ℤ) (lo : -62*M ≤ 200*j) (hi : 200*j ≤ 62*M)
      (away : 200*j ≤ -40*M ∨ 40*M ≤ 200*j) : n j = 1 := by
    have h := foldK j lo hi
    unfold three at h
    rw [outN (j-k) (by omega), outN (j+k) (by omega)] at h
    rcases away with a | a
    · rw [outW (2*j-k) (by omega),
          inside (2*j+k) (by omega) (by omega) (by omega)] at h
      omega
    · rw [outW (2*j+k) (by omega),
          inside (2*j-k) (by omega) (by omega) (by omega)] at h
      omega
  have count (j : ℤ) (lo : -(l : ℤ) ≤ 2*j) (hi : 2*j ≤ (l : ℤ)) :
      three n l j = 2 := by
    by_cases a : 200*j ≤ -40*M
    · unfold three
      rw [outN (j-l) (by omega), quarter j (by omega) (by omega) (by omega),
          quarter (j+l) (by omega) (by omega) (by omega)]
      decide
    by_cases b : 40*M ≤ 200*j
    · unfold three
      rw [outN (j+l) (by omega), quarter j (by omega) (by omega) (by omega),
          quarter (j-l) (by omega) (by omega) (by omega)]
      decide
    rw [foldL j (by omega) (by omega),
        inside (2*j-l) (by omega) (by omega) (by omega),
        inside (2*j+l) (by omega) (by omega) (by omega)]
    decide
  have hsum : (∑ i : Fin l, (2 : ℤ)) = M := by
    refine Eq.trans (sum_congr rfl ?_) total
    intro i _
    have := i.isLt
    exact (count _ (by omega) (by omega)).symm
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  omega

end
end TetraStereo.Combinatorics.ContactDenseProgression

assert_kernel_only TetraStereo.Combinatorics.ContactDenseProgression.square_reflection
assert_kernel_only TetraStereo.Combinatorics.ContactDenseProgression.odd_setting
assert_kernel_only TetraStereo.Combinatorics.ContactDenseProgression.pair_density
assert_kernel_only TetraStereo.Combinatorics.ContactDenseProgression.no_three_differences
assert_kernel_only TetraStereo.Combinatorics.ContactDenseProgression.obstruction_unique
assert_kernel_only TetraStereo.Combinatorics.ContactDenseProgression.skew_factor
assert_kernel_only TetraStereo.Combinatorics.ContactDenseProgression.central_interval
assert_kernel_only TetraStereo.Combinatorics.ContactDenseProgression.two_period_obstruction

import TetraStereo.Combinatorics.FourLawComposition
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

/-- Equality on all translated products of at most k channel readings. -/
def Deck (k : ℕ) (x y : G → I → ℂ) :=
  ∀ L : List (G × I), L.length ≤ k →
    ∑ a, (L.map (fun t => x (a+t.1) t.2)).prod =
    ∑ a, (L.map (fun t => y (a+t.1) t.2)).prod

/-- A pair of expressions in the same formal channel coordinates. -/
inductive Probe (x y : G → I → ℂ) : ℕ → (G → ℂ) → (G → ℂ) → Prop
  | scalar (c : ℂ) : Probe x y 0 (fun _ => c) (fun _ => c)
  | point (t : G) (i : I) : Probe x y 1 (fun a => x (a+t) i) (fun a => y (a+t) i)
  | add {k f g f' g'} : Probe x y k f g → Probe x y k f' g' →
      Probe x y k (fun a => f a + f' a) (fun a => g a + g' a)
  | mul {k l f g f' g'} : Probe x y k f g → Probe x y l f' g' →
      Probe x y (k+l) (fun a => f a * f' a) (fun a => g a * g' a)
  | raise {k l f g} : Probe x y k f g → k ≤ l → Probe x y l f g

variable {f g : G → ℂ}
omit [Fintype G] in
theorem Probe.sum {J : Type} (s : Finset J) {a b : J → G → ℂ}
    (h : ∀ j, Probe x y k (a j) (b j)) :
    Probe x y k (fun u => ∑ j ∈ s, a j u) (fun u => ∑ j ∈ s, b j u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact (Probe.scalar _).raise (Nat.zero_le k)
  | insert j s hj ih => simp only [sum_insert hj]; exact (h j).add ih

def shiftedProd (x : G → I → ℂ) (L : List (G × I)) (a : G) :=
  (L.map (fun t => x (a+t.1) t.2)).prod


def coeff (x : G → I → ℂ) (s : AddChar G ℂ) (i : I) := ∑ a, s a * x a i

theorem coeff_translate (x : G → I → ℂ) (s : AddChar G ℂ) (i : I) (a : G) :
    (∑ t, s t * x (a+t) i) = s (-a) * coeff x s i := by
  unfold coeff
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft a)]
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  change _ = s (-a) * (s (a+t) * x (a+t) i)
  rw [← mul_assoc,← s.map_add_eq_mul,neg_add_cancel_left]

theorem character (s : AddChar G ℂ) (i : I) :
    Probe x y 1 (fun a => s (-a) * coeff x s i) (fun a => s (-a) * coeff y s i) := by
  have z (w : G → I → ℂ) : (fun a => s (-a) * coeff w s i) =
      fun a => ∑ t, s t * w (a+t) i := by funext a; rw [coeff_translate]
  rw [z,z]
  exact Probe.sum univ (fun t => (Probe.scalar (s t)).mul (Probe.point t i))

assert_kernel_only character

end Spectral

end Law

end
end TetraStereo.Four

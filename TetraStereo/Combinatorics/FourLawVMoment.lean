import TetraStereo.Combinatorics.FourLawVTrace

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Closing
open Select
open scoped Classical
variable {D G I : Type} [Fintype D] [AddCommGroup G] [Fintype G]
  {X Y : D → G → I → ℂ} {k : ℕ}

def mixed (X : D → G → I → ℂ) (M : List (AddChar G ℂ × I)) (L : List (G × I)) :=
  ∑ d, ∑ a, modes M (-a) * spectrum (X d) M * shiftedProd (X d) L a

theorem expand (X : D → G → I → ℂ) (s : AddChar G ℂ) (i : I)
    (M : List (AddChar G ℂ × I)) (L : List (G × I)) :
    mixed X ((s,i)::M) L = ∑ t : G, s t * mixed X M ((t,i)::L) := by
  unfold mixed
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (f := fun t a => s t * _)]
  refine sum_congr rfl fun a _ => ?_
  have aux :
      modes ((s,i)::M) (-a) * spectrum (X d) ((s,i)::M) =
        (s (-a) * coeff (X d) s i) * (modes M (-a) * spectrum (X d) M) := by
    simp [modes,spectrum]
    ring
  rw [aux,← coeff_translate,sum_mul,sum_mul]
  exact sum_congr rfl fun t _ => by simp only [shiftedProd,List.map_cons,List.prod_cons]; ring

theorem mixed_eq (eq : ∀ L : List (G × I), L.length ≤ k →
    ∑ d, ∑ a, shiftedProd (X d) L a = ∑ d, ∑ a, shiftedProd (Y d) L a)
    (M : List (AddChar G ℂ × I)) (L : List (G × I)) (le : M.length+L.length ≤ k) :
    mixed X M L = mixed Y M L := by
  induction M generalizing L with
  | nil => simpa [mixed,modes,spectrum] using eq L (by simpa using le)
  | cons t M ih =>
    rw [expand,expand]
    exact sum_congr rfl fun _ _ => by rw [ih _ (by simp only [List.length_cons] at *;omega)]

theorem moment (eq : ∀ L : List (G × I), L.length ≤ k →
    ∑ d, ∑ a, shiftedProd (X d) L a = ∑ d, ∑ a, shiftedProd (Y d) L a)
    (M : List (AddChar G ℂ × I)) (le : M.length ≤ k) (hz : modes M = 0) :
    ∑ d, spectrum (X d) M = ∑ d, spectrum (Y d) M := by
  have h := mixed_eq eq M [] le
  simp only [mixed,hz,AddChar.zero_apply,one_mul,shiftedProd,List.map_nil,List.prod_nil,
    mul_one,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0) h

assert_kernel_only moment

end Closing
end Spectral

end Law

end
end TetraStereo.Four

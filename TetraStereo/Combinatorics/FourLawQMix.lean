import TetraStereo.Combinatorics.FourLawQPhase

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Mirror
variable {N : ℕ} [Fact p.Prime] {x y : ZMod p → Unit → ℂ} {s : AddChar (ZMod p) ℂ}

variable {G : Type} [AddCommGroup G] [Fintype G]
abbrev Values (G : Type) := G → Unit → ℂ

def PairEqual (x b y c : Values G) (k : ℕ) : Prop :=
  ∀ L : List (G × Unit), L.length ≤ k →
    ∑ a, shiftedProd x L a + ∑ a, shiftedProd b L a =
    ∑ a, shiftedProd y L a + ∑ a, shiftedProd c L a

def freq (x : Values G) (L : List (AddChar G ℂ × Unit)) (a : G) :=
  modes L (-a) * spectrum x L

theorem advance (x : Values G) (s : AddChar G ℂ) (L : List (AddChar G ℂ × Unit))
    (M : List (G × Unit)) :
    ∑ a, shiftedProd x M a * freq x ((s,())::L) a =
    ∑ t, s t * ∑ a, shiftedProd x ((t,())::M) a * freq x L a := by
  simp_rw [mul_sum]
  rw [sum_comm (f := fun t a => s t * (shiftedProd x ((t,())::M) a * freq x L a))]
  refine sum_congr rfl fun a _ => ?_
  have h : freq x ((s,())::L) a = (∑ t, s t * x (a+t) ()) * freq x L a := by
    rw [coeff_translate]
    simp [freq,modes,spectrum];ring
  rw [h,sum_mul,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp [shiftedProd];ring

theorem mixed {v b w c : Values G} {k : ℕ} (eq : PairEqual v b w c k)
    (L : List (AddChar G ℂ × Unit)) (M : List (G × Unit)) (h : L.length+M.length ≤ k) :
    ∑ a, shiftedProd v M a * freq v L a + ∑ a, shiftedProd b M a * freq b L a =
    ∑ a, shiftedProd w M a * freq w L a + ∑ a, shiftedProd c M a * freq c L a := by
  induction L generalizing M with
  | nil =>
    simpa [freq,modes,spectrum] using eq M (by simpa using h)
  | cons t L ih =>
    rcases t with ⟨s,⟨⟩⟩
    rw [advance,advance,advance,advance,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_add,← mul_add,ih _ (by simp at h ⊢;omega)]

theorem relation {v b w c : Values G} {k : ℕ} (eq : PairEqual v b w c k)
    (L : List (AddChar G ℂ × Unit)) (h : L.length ≤ k) (hz : modes L = 0) :
    spectrum v L + spectrum b L = spectrum w L + spectrum c L := by
  have e := mixed eq L [] (by simpa using h)
  simp only [freq,hz,shiftedProd,List.map_nil,List.prod_nil,AddChar.zero_apply,one_mul,
    sum_const,card_univ,nsmul_eq_mul,← mul_add] at e
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0) e

assert_kernel_only relation

end Mirror
end Spectral

end Law

end
end TetraStereo.Four

import TetraStereo.Combinatorics.FourLawFLinear

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

variable {f g : G → ℂ}

/-- Induction with arbitrary weights lets the multiplication step use the exact
total degree. In particular, no bound is needed on the number of channels. -/
theorem Probe.weighted (h : Probe x y k f g) (u v : G → ℂ)
    (eq : ∀ L : List (G × I), L.length ≤ k →
      ∑ a, u a * shiftedProd x L a = ∑ a, v a * shiftedProd y L a) :
    ∑ a, u a * f a = ∑ a, v a * g a := by
  induction h generalizing u v with
  | scalar c =>
    have t : ∑ a, u a = ∑ a, v a := by simpa [shiftedProd] using eq [] le_rfl
    rw [← sum_mul, ← sum_mul, t]
  | point t i => simpa [shiftedProd] using eq [(t,i)] le_rfl
  | add _ _ ih jh => simp only [mul_add,sum_add_distrib,ih u v eq,jh u v eq]
  | raise _ le ih => exact ih u v fun L e => eq L (e.trans le)
  | @mul i j f g f' g' _ _ ih jh =>
    simp only [← mul_assoc]
    apply jh (fun a => u a * f a) (fun a => v a * g a)
    intro L hl
    simp only [mul_right_comm (u _) (f _) _,mul_right_comm (v _) (g _) _]
    apply ih (fun a => u a * shiftedProd x L a) (fun a => v a * shiftedProd y L a)
    intro M hm
    simpa only [shiftedProd,List.map_append,List.prod_append,mul_assoc] using
      eq (L ++ M) (by rw [List.length_append]; omega)

theorem Probe.total (h : Probe x y k f g) (eq : Deck k x y) :
    ∑ a, f a = ∑ a, g a := by
  have e := h.weighted (fun _ => 1) (fun _ => 1) (fun L l => by
    simpa only [one_mul] using eq L l)
  simpa only [one_mul] using e

def modes (L : List (AddChar G ℂ × I)) := (L.map Prod.fst).sum
def spectrum (x : G → I → ℂ) (L : List (AddChar G ℂ × I)) :=
  (L.map (fun t => coeff x t.1 t.2)).prod

theorem fourier_list (L : List (AddChar G ℂ × I)) :
    Probe x y L.length
      (fun a => modes L (-a) * spectrum x L)
      (fun a => modes L (-a) * spectrum y L) := by
  induction L with
  | nil =>
    simp [modes,spectrum]
    exact Probe.scalar _
  | cons t L ih =>
    rw [List.length_cons,Nat.add_comm]
    convert (character t.1 t.2).mul ih using 1 <;>
      funext a <;> simp [modes,spectrum] <;> ring

/-- Every zero-sum tuple of frequencies gives an ordinary complex product
identity, including repetitions and mixed channel indices. -/
theorem Deck.relation (eq : Deck k x y) (L : List (AddChar G ℂ × I))
    (le : L.length ≤ k) (hz : modes L = 0) :
    spectrum x L = spectrum y L := by
  have e := ((fourier_list L).raise le).total eq
  simp only [hz,AddChar.zero_apply,one_mul,sum_const,card_univ,nsmul_eq_mul] at e
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0) e

assert_kernel_only Deck.relation

end Spectral

end Law

end
end TetraStereo.Four

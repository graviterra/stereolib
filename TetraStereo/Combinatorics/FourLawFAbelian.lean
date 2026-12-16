import TetraStereo.Combinatorics.FourLawFHelly

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

theorem global_phase {d : ℕ} (r : RankLe G d) (hx : Rational x) (hy : Rational y)
    (eq : Deck k x y) (hk : 6 ≤ k) (hd : 3*(d+1) ≤ k) :
    ∃ a : G, ∀ s : AddChar G ℂ, ∀ i, coeff y s i = s a * coeff x s i := by
  classical
  let J := {t : AddChar G ℂ × I // coeff x t.1 t.2 ≠ 0}
  let S := fun j : J => j.val.1
  let b := fun j : J => j.val.2
  let c := fun j : J => ratio x y (S j) (b j)
  have all : ∃ a : G, ∀ j : J, S j a = c j := by
    by_contra! bad
    choose j hj using bad
    obtain ⟨a,ha⟩ := helly r S c (fun T ht =>
      simultaneous hx eq hk S b (fun t => t.property) T (by omega)) (univ.image j)
    exact hj a (ha _ (mem_image_of_mem _ (mem_univ _)))
  obtain ⟨a,ha⟩ := all
  refine ⟨a,fun s i => ?_⟩
  by_cases hn : coeff x s i ≠ 0
  · have e : s a = coeff y s i / coeff x s i := ha ⟨(s,i),hn⟩
    rw [e,div_mul_cancel₀ _ hn]
  have e := eq.relation [(s,i),(-s,i)] (by simp;omega) (by simp [modes])
  rw [not_ne_iff] at hn
  simp [spectrum,hn] at e
  rw [hn,mul_zero]
  by_contra z
  exact hy.neg _ _ z (e.resolve_left z)

/-- Unrestricted rational multichannel reconstruction by translations.
No Fourier support hypothesis. The index type of the channels can even be
infinite because there are only finitely many possible common shifts. -/
theorem reconstruct {d : ℕ} (r : RankLe G d) (hd : 0 < d)
    (hx : Rational x) (hy : Rational y) (eq : Deck (3*(d+1)) x y) :
    ∃ a : G, y = fun u => x (a+u) := by
  obtain ⟨a,h⟩ := global_phase r hx hy eq (by omega) le_rfl
  exact translate (AddChar.doubleDualEmb a) h

assert_kernel_only global_phase
assert_kernel_only reconstruct
#print axioms reconstruct

end Spectral

end Law

end
end TetraStereo.Four

import TetraStereo.Combinatorics.FourLawFInvert

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

/-- Every frequency is a sum of at most d supported frequencies. Each summand
is allowed to use its own channel. Only the reference signal has to meet this
condition. -/
def Radius (x : G → I → ℂ) (d : ℕ) : Prop :=
  ∀ s : AddChar G ℂ, ∃ L : List (AddChar G ℂ × I),
    L.length ≤ d ∧ modes L = s ∧ spectrum x L ≠ 0

/-- Closing short frequency paths forces a common phase for paths of length
one greater than the radius. -/
theorem Radius.phase {d : ℕ} (h : Radius x d) (eq : Deck (2*d+1) x y) :
    ∃ r : AddChar G ℂ → ℂ, ∀ L : List (AddChar G ℂ × I), L.length ≤ d+1 →
      spectrum y L = r (modes L) * spectrum x L := by
  choose P hp mp nz using h
  have back (s : AddChar G ℂ) : spectrum y (P s) ≠ 0 := by
    have a := eq.relation (P s ++ P (-s))
      (by rw [List.length_append]; have := hp s; have := hp (-s); omega)
      (by rw [modes_append,mp,mp,add_neg_cancel])
    rw [spectrum_append,spectrum_append] at a
    exact left_ne_zero_of_mul (a ▸ mul_ne_zero (nz s) (nz (-s)) :
      spectrum y (P s) * spectrum y (P (-s)) ≠ 0)
  refine ⟨fun s => spectrum x (P (-s)) / spectrum y (P (-s)),?_⟩
  intro L hl
  have e := eq.relation (L ++ P (-(modes L)))
    (by rw [List.length_append]; have := hp (-(modes L)); omega)
    (by rw [modes_append,mp,add_neg_cancel])
  rw [spectrum_append,spectrum_append] at e
  rw [div_mul_eq_mul_div,eq_div_iff (back _),mul_comm (spectrum x (P _))]
  exact e.symm

/-- Extending by one supported frequency multiplies the phase, even at a
frequency where the original arrays vanished. -/
theorem Radius.characterizes {d : ℕ} (h : Radius x d) (r : AddChar G ℂ → ℂ)
    (e : ∀ L : List (AddChar G ℂ × I), L.length ≤ d+1 →
      spectrum y L = r (modes L) * spectrum x L) :
    ∃ χ : AddChar (AddChar G ℂ) ℂ, ∀ s i, coeff y s i = χ s * coeff x s i := by
  have one : r 0 = 1 := by simpa [spectrum,modes] using (e [] (by simp)).symm
  have single (t : AddChar G ℂ) (i : I) : coeff y t i = r t * coeff x t i := by
    simpa [modes,spectrum] using e [(t,i)] (by simp)
  have along (s t : AddChar G ℂ) (i : I) (hi : coeff x t i ≠ 0) :
      r (t+s) = r t * r s := by
    obtain ⟨L,hl,hm,hn⟩ := h s
    have a := e ((t,i)::L) (by simp; omega)
    have b := e L (by omega)
    change coeff y t i * spectrum y L = r (t + modes L) * (coeff x t i * spectrum x L) at a
    rw [single,b,hm] at a
    apply mul_right_cancel₀ (mul_ne_zero hi hn)
    rw [← a]; ring
  have path (s : AddChar G ℂ) (L : List (AddChar G ℂ × I)) (hn : spectrum x L ≠ 0) :
      r (modes L + s) = r (modes L) * r s := by
    induction L with
    | nil => simp [modes,one]
    | cons t L ih =>
      change coeff x t.1 t.2 * spectrum x L ≠ 0 at hn
      change r (t.1 + modes L + s) = r (t.1 + modes L) * r s
      rw [add_assoc,along _ _ _ (left_ne_zero_of_mul hn),along _ _ _ (left_ne_zero_of_mul hn),
        ih (right_ne_zero_of_mul hn),mul_assoc]
  have mult (t s : AddChar G ℂ) : r (t+s) = r t * r s := by
    obtain ⟨L,_,rfl,hn⟩ := h t
    exact path s L hn
  exact ⟨⟨r,one,mult⟩,single⟩

/-- Order 2d+1 suffices for complex multi-channel data of Fourier radius d.
No rationality, non-vanishing assumption on y or bound on the number of channels. -/
theorem Radius.reconstruct {d : ℕ} (h : Radius x d) (eq : Deck (2*d+1) x y) :
    ∃ a : G, y = fun u => x (a+u) := by
  obtain ⟨r,e⟩ := h.phase eq
  obtain ⟨χ,f⟩ := h.characterizes r e
  exact translate χ f

assert_kernel_only Radius.reconstruct

end Spectral

end Law

end
end TetraStereo.Four

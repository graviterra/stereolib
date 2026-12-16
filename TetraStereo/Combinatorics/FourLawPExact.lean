import TetraStereo.Combinatorics.FourLawPCases

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

def Sufficient (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) : Prop :=
  ∀ (I : Type) (x y : G → I → ℂ), Rational x → Rational y → Deck k x y →
    ∃ a : G, y = fun u => x (a+u)

theorem sufficient_mono (hk : k ≤ l) (h : Sufficient G k) : Sufficient G l :=
  fun I x y hx hy eq => h I x y hx hy (fun L h => eq L (h.trans hk))

theorem simple_fails (h : Collision G k) : ¬ Sufficient G k := by
  obtain ⟨x,y,hx,hy,eq,bad⟩ := h
  exact fun t => bad (t _ x y hx hy eq)

theorem double_fails (h : Witness.Obstruction G k) : ¬ Sufficient G k := by
  obtain ⟨x,y,hx,hy,eq,bad⟩ := h
  exact fun t => bad (t _ x y hx hy eq)

theorem cardinal_lower [IsAddCyclic G] (h : 4 ≤ Fintype.card G) (ev : Even (Fintype.card G))
    (s : Shape (Fintype.card G) k) : ¬ Sufficient G (k-1) := by
  have base : ¬ Sufficient G 3 :=
    simple_fails (cyclic_pull (dvd_refl _) (Witness.anti_collision h ev))
  cases s with
  | six d => exact simple_fails (cyclic_pull d Witness.six_collision)
  | two r s hr hs r3 s3 ne d =>
    haveI : NeZero r := ⟨hr.ne_zero⟩
    haveI : NeZero s := ⟨hs.ne_zero⟩
    exact double_fails (Witness.lower_six d s3 r3 (hs.odd_of_ne_two (by omega))
      (hr.odd_of_ne_two (by omega)) ((Nat.coprime_primes hr hs).mpr ne))
  | mixed a b q hq h5 sz d =>
    haveI : NeZero q := ⟨hq.ne_zero⟩
    exact double_fails (Witness.lower_five d (by omega) (hq.odd_of_ne_two (by omega)))
  | twice => exact base
  | power => exact base

theorem cardinal_upper [IsAddCyclic G] (s : Shape (Fintype.card G) k) : Sufficient G k := by
  have six : Sufficient G 6 := fun _ _ _ hx hy eq => reconstruct additive_cyclic
    (by decide) hx hy eq
  intro I x y hx hy eq
  cases s with
  | six => exact six I x y hx hy eq
  | two => exact six I x y hx hy eq
  | mixed a b q hq h5 size _ =>
    obtain ⟨u,h⟩ := five_phase size hq h5 hx hy eq
    exact translate (AddChar.doubleDualEmb u) h
  | twice b q hq h5 size =>
    obtain ⟨u,h⟩ := safe_phase size hq h5 hx hy eq
    exact translate (AddChar.doubleDualEmb u) h
  | power a size => exact order_four (.inr ⟨a,size⟩) hx hy eq

/-- Exact threshold, including necessity, for arbitrarily many rational
channels on a cyclic group of even order N ≥ 4. -/
theorem cyclic_threshold [IsAddCyclic G] (h : 4 ≤ Fintype.card G) (ev : Even (Fintype.card G)) :
    Sufficient G k ↔ stageOrder (Fintype.card G) ≤ k := by
  have s := stage_shape _ h ev
  constructor
  · intro t
    by_contra! bad
    exact cardinal_lower h ev s (sufficient_mono (by omega) t)
  exact fun ht => sufficient_mono ht (cardinal_upper s)

assert_kernel_only cyclic_threshold
#print axioms cyclic_threshold

end Spectral

end Law

end
end TetraStereo.Four

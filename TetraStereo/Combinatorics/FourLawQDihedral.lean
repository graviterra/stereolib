import TetraStereo.Combinatorics.FourLawQTwin

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Mirror
variable {N : ℕ} [Fact p.Prime] {x y : ZMod p → Unit → ℂ} {s : AddChar (ZMod p) ℂ}

theorem Together.reverse (h : Together x y) : Together x (back y) := by
  intro L hl
  have e := h L hl
  rw [e,show back (back y) = y by funext a;simp [back],add_comm]

theorem oriented (hp : Odd p) (hx : Rational x) (hy : Rational y) (h : Together x y)
    (hs : s ≠ 0) (nz : amp x s ≠ 0) (e : bis x s = bis y s) : ∃ a, y = fun u => x (a+u) := by
  have ny : amp y s ≠ 0 := left_ne_zero_of_mul
    ((h.power s) ▸ (mul_ne_zero nz (hx.neg s () nz)) :
      amp y s * amp y (-s) ≠ 0)
  have cop : Nat.Coprime 2 (Fintype.card (ZMod p)) := by
    rw [ZMod.card,Nat.prime_two.coprime_iff_not_dvd]
    obtain ⟨m,hm⟩ := hp;omega
  have nn := hx.neg _ () (hx.unit s () cop nz)
  have a : amp y (2 • s) * amp x s ^ 2 = amp x (2 • s) * amp y s ^ 2 := by
    apply mul_right_cancel₀ (show amp x (-(2 • s)) ≠ 0 from nn)
    unfold bis at e
    linear_combination amp y (2 • s) * e - amp y s ^ 2 * h.power (2 • s)
  obtain ⟨r,hr,g⟩ := doubled hp hx hy nz ny a
  exact from_phase hx hy h.mean hs hr g

/-- Rational signals at odd prime length are determined up to translation
and reflection by the reflection-pooled correlations through order three. -/
theorem dihedral (hp : Odd p) (hx : Rational x) (hy : Rational y) (h : Together x y) :
    (∃ a, y = fun u => x (a+u)) ∨ (∃ a, back y = fun u => x (a+u)) := by
  by_cases live : ∃ t, t ≠ 0 ∧ amp x t ≠ 0
  · obtain ⟨t,ht,nz⟩ := live
    rcases h.orient t with e|e
    · exact .inl (oriented hp hx hy h ht nz e)
    exact .inr (oriented hp hx (fun a => hy (-a)) h.reverse ht nz e)
  push Not at live
  have eq : x = y := by
    apply separate
    rintro t ⟨⟩
    by_cases ht : t = 0
    · subst t;exact h.mean
    change amp x t = amp y t
    rw [live t ht]
    by_contra z
    have e := h.power t
    rw [live t ht,zero_mul] at e
    exact mul_ne_zero (Ne.symm z) (hy.neg t () (Ne.symm z)) e.symm
  exact .inl ⟨0,by simp [eq]⟩

assert_kernel_only dihedral
#print axioms dihedral

end Mirror
end Spectral

end Law

end
end TetraStereo.Four

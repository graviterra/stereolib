import TetraStereo.Combinatorics.FourLawUSparse

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}

theorem solid (x : Word n) (e : ∀ i, x i = true) : Wins x := by
  have h : x ∈ blocks x := blocks_spec.mpr ⟨⟨(1,0),by funext i;simp [place,step]⟩,e _⟩
  refine exact_fit h (f := fun _ => 1) ((Order.const _).raise (by decide)) one_ne_zero ?_
  intro z hz ne
  obtain ⟨⟨m,rfl⟩,_⟩ := blocks_spec.mp hz
  exact (ne (by funext i;simp [place,step,e])).elim

theorem empty_flip (x : Word n) (e : (ones x).card = 0) : Wins (flip x) := by
  apply solid
  intro i
  have a : i ∉ ones x := by rw [card_eq_zero.mp e];simp
  simpa [ones,flip] using a

variable [Fact p.Prime] {v : Word p}

theorem small_side (hp : p ≤ 13) (v : Word p)
    (e : (ones v).card ≤ p/2) : Wins v ∨ Wins (flip v) := by
  by_cases g : (ones v).card = 0
  · exact Or.inr (empty_flip v g)
  left
  by_cases a : (ones v).card ≤ 4
  · exact four v (by omega) a
  by_cases b : (ones v).card = 5
  · exact five v b (by omega)
  have pr := (Fact.out : p.Prime)
  have eq : p = 13 := by
    have h : p ≠ 12 := by intro t;rw [t] at pr;revert pr;decide
    omega
  subst p
  exact balanced v (by omega)

/-- Actual coverage. Every odd prime through thirteen admits at least
one forced rooted block for one of its two orientations. -/
theorem through_thirteen (hp : p ≤ 13) (v : Word p) : Wins v ∨ Wins (flip v) := by
  by_cases e : (ones v).card ≤ p/2
  · exact small_side hp v e
  have h := wt_flip v
  rw [wt_card,wt_card] at h
  have a : (ones (flip v)).card + (ones v).card = p := by
    exact_mod_cast (show ((ones (flip v)).card:ℝ) + (ones v).card = p by linarith)
  have b := (small_side hp (flip v) (by omega)).symm
  rwa [show flip (flip v) = v by funext i;simp [flip]] at b

theorem decodes_thirteen (odd : Odd p) (hp : p ≤ 13) (v : Word p) :
    (program (parityCounts 6 v)).Nonempty :=
  (exact_success odd v).mpr (through_thirteen hp v)

assert_kernel_only through_thirteen
assert_kernel_only decodes_thirteen
#print axioms through_thirteen

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four

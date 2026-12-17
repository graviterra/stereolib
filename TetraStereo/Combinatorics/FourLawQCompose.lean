import TetraStereo.Combinatorics.FourLawQRowsDown

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Fold
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {k : ℕ}

variable {b : ℕ}

theorem recover (hp : Odd p) (suf : Sufficient (Half p) b) (ev : Even k)
    (sz : 3*b ≤ k) (same : wt x = wt y) (eq : scans k x = scans k y) : x ∈ views y := by
  have deck := down_deck (light_deck ev sz same (no_tie hp _) eq)
  obtain ⟨g,h⟩ := suf _ _ _ (down_rat _) (down_rat _) deck
  refine Mirror.one_row hp (a := (chooseDir p g).toMul) (b := (chooseDir p 0).toMul) ?_
  intro L hl
  have e := congrFun (congrFun h 0) (⟨L,hl⟩ : Channel p 3)
  rw [add_zero] at e
  exact Complex.ofReal_injective e.symm

/-- Quotient by reversal before applying the second reconstruction. -/
theorem compose (hp : Odd p) (suf : Sufficient (Half p) b) (ev : Even k)
    (two : 2 ≤ k) (sz : 3*b ≤ k) : orderAt p ≤ k := by
  apply cutoff.mpr
  intro v w eq
  rcases wt_layer (project_scans two eq.symm) with h|h
  · exact recover hp suf ev sz h eq
  have fy : flip w ∈ views w := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i;simp [flip,step]
  have e := recover hp suf ev sz h (eq.trans (view_eq fy _).symm)
  exact (cutoff (n := p) (k := orderAt p)).mp le_rfl v w
    ((view_eq e _).trans (view_eq fy _))

theorem odd_half (hp : Odd p) (m : Odd ((p-1)/2)) : orderAt p ≤ 12 := by
  have t : Sufficient (Half p) 4 := fun _ _ _ hx hy eq =>
    order_four (.inl (by rwa [size hp])) hx hy eq
  exact compose hp t (by decide) (by decide) (by decide)

theorem three_mod_four (hp : p % 4 = 3) : orderAt p ≤ 12 :=
  odd_half (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))

theorem even_half (hp : Odd p) (h : 4 ≤ (p-1)/2) (ev : Even ((p-1)/2)) :
    orderAt p ≤ 2*((3*stageOrder ((p-1)/2)+1)/2) := by
  have t : Sufficient (Half p) (stageOrder ((p-1)/2)) := by
    rw [cyclic_threshold (by rwa [size hp]) (by rwa [size hp]),size hp]
  refine compose hp t (even_two.mul_right _) ?_ (by omega)
  unfold stageOrder
  split_ifs <;> decide

assert_kernel_only three_mod_four
assert_kernel_only even_half

end Fold
end Spectral

end Law

end
end TetraStereo.Four
